import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t171434 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t171434_ok : checkTreeNode 11 72 12 [7,1,0,2,0,3,11,6,4,5] [] [] t171434 = true := by
  decide +kernel
def t171433 : CertTree := (.dual 10005 [(556,p 0xa94730839441c834618820c2),(1111,p 0x111ce61220c4)] [])
theorem t171433_ok : checkTreeNode 11 72 12 [7,1,0,2,11,3,0,6,4,5] [] [] t171433 = true := by
  decide +kernel
def t171432 : CertTree := (.dual 4 [(1,p 0x1120e61a2948)] [])
theorem t171432_ok : checkTreeNode 11 72 12 [7,1,11,2,0,3,0,6,4,5] [] [] t171432 = true := by
  decide +kernel
def t171431 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t171431_ok : checkTreeNode 11 72 12 [7,1,0,2,0,3,0,6,4,5] [11] [] t171431 = true := by
  decide +kernel
def t135962 : CertTree := (.branch false t171431 [(2,t171432),(4,t171433),(6,t171434)])
theorem t135962_ok : checkTreeNode 11 72 11 [7,1,0,2,0,3,0,6,4,5] [] [] t135962 = true := by
  dsimp only [t135962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171431_ok,t171432_ok,t171433_ok,t171434_ok]
  decide +kernel
def t135961 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t135961_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,10,8,4,5] [] [] t135961 = true := by
  decide +kernel
def t135960 : CertTree := (.conflictDup 3 5 7 9)
theorem t135960_ok : checkTreeNode 11 72 11 [6,1,0,2,10,3,0,8,4,5] [] [] t135960 = true := by
  decide +kernel
def t135959 : CertTree := (.conflictDup 0 3 7 10)
theorem t135959_ok : checkTreeNode 11 72 11 [6,1,10,2,0,3,0,8,4,5] [] [] t135959 = true := by
  decide +kernel
def t135958 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135958_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,0,8,4,5] [10] [] t135958 = true := by
  decide +kernel
def t135957 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t135957_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,8,10,4,5] [] [] t135957 = true := by
  decide +kernel
def t135956 : CertTree := (.dual 10002 [(617,p 0x15290714830a41452083c718830c2),(124,p 0x54941c420c34618828c2)] [])
theorem t135956_ok : checkTreeNode 11 72 11 [6,1,0,2,10,3,8,0,4,5] [] [] t135956 = true := by
  decide +kernel
def t135955 : CertTree := (.conflictDup 1 3 5 7)
theorem t135955_ok : checkTreeNode 11 72 11 [6,1,10,2,0,3,8,0,4,5] [] [] t135955 = true := by
  decide +kernel
def t135954 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t135954_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,8,0,4,5] [10] [] t135954 = true := by
  decide +kernel
def t97110 : CertTree := (.advance 7 9 t135962)
theorem t97110_ok : checkTreeNode 11 72 10 [7,1,0,2,0,3,0,6,4,5] [] [] t97110 = true := by
  dsimp only [t97110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135962_ok]
  decide +kernel
def t97109 : CertTree := (.branch false t135958 [(2,t135959),(4,t135960),(6,t135961)])
theorem t97109_ok : checkTreeNode 11 72 10 [6,1,0,2,0,3,0,8,4,5] [] [] t97109 = true := by
  dsimp only [t97109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135958_ok,t135959_ok,t135960_ok,t135961_ok]
  decide +kernel
def t97108 : CertTree := (.branch false t135954 [(2,t135955),(4,t135956),(7,t135957)])
theorem t97108_ok : checkTreeNode 11 72 10 [6,1,0,2,0,3,8,0,4,5] [] [] t97108 = true := by
  dsimp only [t97108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135954_ok,t135955_ok,t135956_ok,t135957_ok]
  decide +kernel
def t97107 : CertTree := (.conflictDup 5 7 7 9)
theorem t97107_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,9,8,4,7] [] [] t97107 = true := by
  decide +kernel
def t97106 : CertTree := (.conflictDup 3 5 8 10)
theorem t97106_ok : checkTreeNode 11 72 10 [5,1,0,2,9,3,0,8,4,7] [] [] t97106 = true := by
  decide +kernel
def t97105 : CertTree := (.conflictDup 2 4 8 10)
theorem t97105_ok : checkTreeNode 11 72 10 [5,1,9,2,0,3,0,8,4,7] [] [] t97105 = true := by
  decide +kernel
def t97104 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97104_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,0,8,4,7] [9] [] t97104 = true := by
  decide +kernel
def t97103 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t97103_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,9,8,7,6] [] [] t97103 = true := by
  decide +kernel
def t97102 : CertTree := (.dual 9996 [(833,p 0xa94730839441c834618830c2)] [])
theorem t97102_ok : checkTreeNode 11 72 10 [4,1,0,2,9,3,0,8,7,6] [] [] t97102 = true := by
  decide +kernel
def t97101 : CertTree := (.dual 4 [(1,p 0x1120e61a2948),(1,p 0x294a)] [])
theorem t97101_ok : checkTreeNode 11 72 10 [4,1,9,2,0,3,0,8,7,6] [] [] t97101 = true := by
  decide +kernel
def t97100 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97100_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,0,8,7,6] [9] [] t97100 = true := by
  decide +kernel
def t97099 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t97099_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,8,9,7,6] [] [] t97099 = true := by
  decide +kernel
def t97098 : CertTree := (.conflictDup 3 5 5 7)
theorem t97098_ok : checkTreeNode 11 72 10 [4,1,0,2,9,3,8,0,7,6] [] [] t97098 = true := by
  decide +kernel
def t97097 : CertTree := (.conflictDup 2 4 5 7)
theorem t97097_ok : checkTreeNode 11 72 10 [4,1,9,2,0,3,8,0,7,6] [] [] t97097 = true := by
  decide +kernel
def t97096 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97096_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,8,0,7,6] [9] [] t97096 = true := by
  decide +kernel
def t97095 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t97095_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,9,7,8,6] [] [] t97095 = true := by
  decide +kernel
def t97094 : CertTree := (.conflictDup 3 6 8 10)
theorem t97094_ok : checkTreeNode 11 72 10 [4,1,0,2,9,3,0,7,8,6] [] [] t97094 = true := by
  decide +kernel
def t97093 : CertTree := (.conflictDup 0 3 8 10)
theorem t97093_ok : checkTreeNode 11 72 10 [4,1,9,2,0,3,0,7,8,6] [] [] t97093 = true := by
  decide +kernel
def t97092 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97092_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,0,7,8,6] [9] [] t97092 = true := by
  decide +kernel
def t97091 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97091_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,9,8,6,7] [] [] t97091 = true := by
  decide +kernel
def t97090 : CertTree := (.conflictDup 3 6 7 9)
theorem t97090_ok : checkTreeNode 11 72 10 [4,1,0,2,9,3,0,8,6,7] [] [] t97090 = true := by
  decide +kernel
def t97089 : CertTree := (.conflictDup 0 3 7 9)
theorem t97089_ok : checkTreeNode 11 72 10 [4,1,9,2,0,3,0,8,6,7] [] [] t97089 = true := by
  decide +kernel
def t97088 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97088_ok : checkTreeNode 11 72 10 [4,1,0,2,0,3,0,8,6,7] [9] [] t97088 = true := by
  decide +kernel
def t59401 : CertTree := (.advance 8 10 t97110)
theorem t59401_ok : checkTreeNode 11 72 9 [7,1,0,2,0,3,0,6,4,5] [] [] t59401 = true := by
  dsimp only [t59401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97110_ok]
  decide +kernel
def t59400 : CertTree := (.advance 8 10 t97109)
theorem t59400_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,0,8,4,5] [] [] t59400 = true := by
  dsimp only [t59400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97109_ok]
  decide +kernel
def t59399 : CertTree := (.advance 8 10 t97108)
theorem t59399_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,8,0,4,5] [] [] t59399 = true := by
  dsimp only [t59399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97108_ok]
  decide +kernel
def t59398 : CertTree := (.dual 9998 [(833,p 0x2aa92730739439c834618830c2),(2500,p 0x2239ce),(834,p 0x4210)] [])
theorem t59398_ok : checkTreeNode 11 72 9 [6,1,0,2,8,3,0,0,4,5] [] [] t59398 = true := by
  decide +kernel
def t59397 : CertTree := (.conflictDup 1 3 8 10)
theorem t59397_ok : checkTreeNode 11 72 9 [6,1,8,2,0,3,0,0,4,5] [] [] t59397 = true := by
  decide +kernel
def t59396 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59396_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,0,0,4,5] [8] [] t59396 = true := by
  decide +kernel
def t59395 : CertTree := (.branch false t97104 [(2,t97105),(4,t97106),(6,t97107)])
theorem t59395_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,0,8,4,7] [] [] t59395 = true := by
  dsimp only [t59395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97104_ok,t97105_ok,t97106_ok,t97107_ok]
  decide +kernel
def t59394 : CertTree := (.conflictDup 5 7 8 10)
theorem t59394_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,8,0,4,7] [] [] t59394 = true := by
  decide +kernel
def t59393 : CertTree := (.conflictDup 4 6 8 10)
theorem t59393_ok : checkTreeNode 11 72 9 [5,1,0,2,8,3,0,0,4,7] [] [] t59393 = true := by
  decide +kernel
def t59392 : CertTree := (.conflictDup 1 4 8 10)
theorem t59392_ok : checkTreeNode 11 72 9 [5,1,8,2,0,3,0,0,4,7] [] [] t59392 = true := by
  decide +kernel
def t59391 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59391_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,0,0,4,7] [8] [] t59391 = true := by
  decide +kernel
def t59390 : CertTree := (.branch false t97100 [(2,t97101),(4,t97102),(6,t97103)])
theorem t59390_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,0,8,7,6] [] [] t59390 = true := by
  dsimp only [t59390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97100_ok,t97101_ok,t97102_ok,t97103_ok]
  decide +kernel
def t59389 : CertTree := (.branch false t97096 [(2,t97097),(4,t97098),(7,t97099)])
theorem t59389_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,8,0,7,6] [] [] t59389 = true := by
  dsimp only [t59389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97096_ok,t97097_ok,t97098_ok,t97099_ok]
  decide +kernel
def t59388 : CertTree := (.conflictDup 3 6 8 10)
theorem t59388_ok : checkTreeNode 11 72 9 [4,1,0,2,8,3,0,0,7,6] [] [] t59388 = true := by
  decide +kernel
def t59387 : CertTree := (.conflictDup 0 3 8 10)
theorem t59387_ok : checkTreeNode 11 72 9 [4,1,8,2,0,3,0,0,7,6] [] [] t59387 = true := by
  decide +kernel
def t59386 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59386_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,0,0,7,6] [8] [] t59386 = true := by
  decide +kernel
def t59385 : CertTree := (.branch false t97092 [(2,t97093),(4,t97094),(6,t97095)])
theorem t59385_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,0,7,8,6] [] [] t59385 = true := by
  dsimp only [t59385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97092_ok,t97093_ok,t97094_ok,t97095_ok]
  decide +kernel
def t59384 : CertTree := (.dual 4999 [(128,p 0x54a4a0524e25262239482c518828c2),(513,p 0x54a4a0524e25261e394824418820c2),(128,p 0x2a4a5025271e314824418820c2)] [])
theorem t59384_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,8,7,0,6] [] [] t59384 = true := by
  decide +kernel
def t59383 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59383_ok : checkTreeNode 11 72 9 [4,1,0,2,8,3,0,7,0,6] [] [] t59383 = true := by
  decide +kernel
def t59382 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59382_ok : checkTreeNode 11 72 9 [4,1,8,2,0,3,0,7,0,6] [] [] t59382 = true := by
  decide +kernel
def t59381 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59381_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,0,7,0,6] [8] [] t59381 = true := by
  decide +kernel
def t59380 : CertTree := (.branch false t97088 [(2,t97089),(4,t97090),(6,t97091)])
theorem t59380_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,0,8,6,7] [] [] t59380 = true := by
  dsimp only [t59380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97088_ok,t97089_ok,t97090_ok,t97091_ok]
  decide +kernel
def t59379 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t59379_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,8,0,6,7] [] [] t59379 = true := by
  decide +kernel
def t59378 : CertTree := (.conflictDup 3 6 8 10)
theorem t59378_ok : checkTreeNode 11 72 9 [4,1,0,2,8,3,0,0,6,7] [] [] t59378 = true := by
  decide +kernel
def t59377 : CertTree := (.conflictDup 0 3 8 10)
theorem t59377_ok : checkTreeNode 11 72 9 [4,1,8,2,0,3,0,0,6,7] [] [] t59377 = true := by
  decide +kernel
def t59376 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59376_ok : checkTreeNode 11 72 9 [4,1,0,2,0,3,0,0,6,7] [8] [] t59376 = true := by
  decide +kernel
def t30227 : CertTree := (.conflictDup 5 7 7 9)
theorem t30227_ok : checkTreeNode 11 72 8 [0,1,0,2,0,3,7,6,4,5] [] [] t30227 = true := by
  decide +kernel
def t30226 : CertTree := (.conflictDup 3 5 8 10)
theorem t30226_ok : checkTreeNode 11 72 8 [0,1,0,2,7,3,0,6,4,5] [] [] t30226 = true := by
  decide +kernel
def t30225 : CertTree := (.conflictDup 2 4 8 10)
theorem t30225_ok : checkTreeNode 11 72 8 [0,1,7,2,0,3,0,6,4,5] [] [] t30225 = true := by
  decide +kernel
def t30224 : CertTree := (.advance 0 2 t59401)
theorem t30224_ok : checkTreeNode 11 72 8 [7,1,0,2,0,3,0,6,4,5] [] [] t30224 = true := by
  dsimp only [t30224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59401_ok]
  decide +kernel
def t30223 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30223_ok : checkTreeNode 11 72 8 [0,1,0,2,0,3,0,6,4,5] [7] [] t30223 = true := by
  decide +kernel
def t30222 : CertTree := (.branch false t59396 [(2,t59397),(4,t59398),(6,t59399),(7,t59400)])
theorem t30222_ok : checkTreeNode 11 72 8 [6,1,0,2,0,3,0,0,4,5] [] [] t30222 = true := by
  dsimp only [t30222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59396_ok,t59397_ok,t59398_ok,t59399_ok,t59400_ok]
  decide +kernel
def t30221 : CertTree := (.branch false t59391 [(2,t59392),(4,t59393),(6,t59394),(7,t59395)])
theorem t30221_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,0,0,4,7] [] [] t30221 = true := by
  dsimp only [t30221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59391_ok,t59392_ok,t59393_ok,t59394_ok,t59395_ok]
  decide +kernel
def t30220 : CertTree := (.dual 17 [(1,p 0x15294914a41528e622414834618828c2),(1,p 0x15294914a41320e61a314824418820c2)] [])
theorem t30220_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,0,7,4,0] [] [] t30220 = true := by
  decide +kernel
def t30219 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30219_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,7,0,4,0] [] [] t30219 = true := by
  decide +kernel
def t30218 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30218_ok : checkTreeNode 11 72 8 [5,1,0,2,7,3,0,0,4,0] [] [] t30218 = true := by
  decide +kernel
def t30217 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30217_ok : checkTreeNode 11 72 8 [5,1,7,2,0,3,0,0,4,0] [] [] t30217 = true := by
  decide +kernel
def t30216 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30216_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,0,0,4,0] [7] [] t30216 = true := by
  decide +kernel
def t30215 : CertTree := (.branch false t59386 [(2,t59387),(4,t59388),(6,t59389),(7,t59390)])
theorem t30215_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,0,0,7,6] [] [] t30215 = true := by
  dsimp only [t30215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59386_ok,t59387_ok,t59388_ok,t59389_ok,t59390_ok]
  decide +kernel
def t30214 : CertTree := (.branch false t59381 [(2,t59382),(4,t59383),(6,t59384),(8,t59385)])
theorem t30214_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,0,7,0,6] [] [] t30214 = true := by
  dsimp only [t30214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59381_ok,t59382_ok,t59383_ok,t59384_ok,t59385_ok]
  decide +kernel
def t30213 : CertTree := (.dual 10000 [(435,p 0xaaa520e290622394834618828c2),(435,p 0xaaa4a0e25061e394824418820c2),(434,p 0xaaa4a0e21061e314824418820c2)] [])
theorem t30213_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,7,0,0,6] [] [] t30213 = true := by
  decide +kernel
def t30212 : CertTree := (.dual 9998 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0x9a239ce),(833,p 0x264210),(2500,p 0x4a52)] [])
theorem t30212_ok : checkTreeNode 11 72 8 [4,1,0,2,7,3,0,0,0,6] [] [] t30212 = true := by
  decide +kernel
def t30211 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t30211_ok : checkTreeNode 11 72 8 [4,1,7,2,0,3,0,0,0,6] [] [] t30211 = true := by
  decide +kernel
def t30210 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30210_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,0,0,0,6] [7] [] t30210 = true := by
  decide +kernel
def t30209 : CertTree := (.branch false t59376 [(2,t59377),(4,t59378),(6,t59379),(7,t59380)])
theorem t30209_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,0,0,6,7] [] [] t30209 = true := by
  dsimp only [t30209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59376_ok,t59377_ok,t59378_ok,t59379_ok,t59380_ok]
  decide +kernel
def t30208 : CertTree := (.dual 17 [(1,p 0x15294914a41528e622414834618828c2),(1,p 0x15294914a41320e61a314824418820c2)] [])
theorem t30208_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,0,7,6,0] [] [] t30208 = true := by
  decide +kernel
def t30207 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30207_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,7,0,6,0] [] [] t30207 = true := by
  decide +kernel
def t30206 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30206_ok : checkTreeNode 11 72 8 [4,1,0,2,7,3,0,0,6,0] [] [] t30206 = true := by
  decide +kernel
def t30205 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30205_ok : checkTreeNode 11 72 8 [4,1,7,2,0,3,0,0,6,0] [] [] t30205 = true := by
  decide +kernel
def t30204 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30204_ok : checkTreeNode 11 72 8 [4,1,0,2,0,3,0,0,6,0] [7] [] t30204 = true := by
  decide +kernel
def t12430 : CertTree := (.branch false t30223 [(0,t30224),(2,t30225),(4,t30226),(6,t30227)])
theorem t12430_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,0,6,4,5] [] [] t12430 = true := by
  dsimp only [t12430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30223_ok,t30224_ok,t30225_ok,t30226_ok,t30227_ok]
  decide +kernel
def t12429 : CertTree := (.conflictDup 5 7 8 10)
theorem t12429_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,6,0,4,5] [] [] t12429 = true := by
  decide +kernel
def t12428 : CertTree := (.conflictDup 4 6 8 10)
theorem t12428_ok : checkTreeNode 11 72 7 [0,1,0,2,6,3,0,0,4,5] [] [] t12428 = true := by
  decide +kernel
def t12427 : CertTree := (.conflictDup 1 4 8 10)
theorem t12427_ok : checkTreeNode 11 72 7 [0,1,6,2,0,3,0,0,4,5] [] [] t12427 = true := by
  decide +kernel
def t12426 : CertTree := (.advance 0 2 t30222)
theorem t12426_ok : checkTreeNode 11 72 7 [6,1,0,2,0,3,0,0,4,5] [] [] t12426 = true := by
  dsimp only [t12426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30222_ok]
  decide +kernel
def t12425 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12425_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,0,0,4,5] [6] [] t12425 = true := by
  decide +kernel
def t12424 : CertTree := (.branch false t30216 [(2,t30217),(4,t30218),(6,t30219),(7,t30220),(9,t30221)])
theorem t12424_ok : checkTreeNode 11 72 7 [5,1,0,2,0,3,0,0,4,0] [] [] t12424 = true := by
  dsimp only [t12424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30216_ok,t30217_ok,t30218_ok,t30219_ok,t30220_ok,t30221_ok]
  decide +kernel
def t12423 : CertTree := (.branch false t30210 [(2,t30211),(4,t30212),(6,t30213),(7,t30214),(8,t30215)])
theorem t12423_ok : checkTreeNode 11 72 7 [4,1,0,2,0,3,0,0,0,6] [] [] t12423 = true := by
  dsimp only [t12423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30210_ok,t30211_ok,t30212_ok,t30213_ok,t30214_ok,t30215_ok]
  decide +kernel
def t12422 : CertTree := (.branch false t30204 [(2,t30205),(4,t30206),(6,t30207),(7,t30208),(9,t30209)])
theorem t12422_ok : checkTreeNode 11 72 7 [4,1,0,2,0,3,0,0,6,0] [] [] t12422 = true := by
  dsimp only [t12422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30204_ok,t30205_ok,t30206_ok,t30207_ok,t30208_ok,t30209_ok]
  decide +kernel
def t12421 : CertTree := (.dual 9997 [(588,p 0x2aa94941528e622414834618828c2),(588,p 0x2aa94941320e61a314824418820c2),(2353,p 0x2a4a52)] [])
theorem t12421_ok : checkTreeNode 11 72 7 [4,1,0,2,0,3,0,6,0,0] [] [] t12421 = true := by
  decide +kernel
def t12420 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12420_ok : checkTreeNode 11 72 7 [4,1,0,2,0,3,6,0,0,0] [] [] t12420 = true := by
  decide +kernel
def t12419 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12419_ok : checkTreeNode 11 72 7 [4,1,0,2,6,3,0,0,0,0] [] [] t12419 = true := by
  decide +kernel
def t12418 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12418_ok : checkTreeNode 11 72 7 [4,1,6,2,0,3,0,0,0,0] [] [] t12418 = true := by
  decide +kernel
def t12417 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12417_ok : checkTreeNode 11 72 7 [4,1,0,2,0,3,0,0,0,0] [6] [] t12417 = true := by
  decide +kernel
def t3873 : CertTree := (.branch false t12425 [(0,t12426),(2,t12427),(4,t12428),(6,t12429),(7,t12430)])
theorem t3873_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,0,0,4,5] [] [] t3873 = true := by
  dsimp only [t3873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12425_ok,t12426_ok,t12427_ok,t12428_ok,t12429_ok,t12430_ok]
  decide +kernel
def t3872 : CertTree := (.dual 10006 [(455,p 0x2a529229482a51cc44829068c310d),(909,p 0x2a529229482641cc3462904883107),(1818,p 0x14a505),(909,p 0x14a503)] [])
theorem t3872_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,0,5,4,0] [] [] t3872 = true := by
  decide +kernel
def t3871 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c729058a3109),(2,p 0xa94a485)] [])
theorem t3871_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,5,0,4,0] [] [] t3871 = true := by
  decide +kernel
def t3870 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t3870_ok : checkTreeNode 11 72 6 [0,1,0,2,5,3,0,0,4,0] [] [] t3870 = true := by
  decide +kernel
def t3869 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t3869_ok : checkTreeNode 11 72 6 [0,1,5,2,0,3,0,0,4,0] [] [] t3869 = true := by
  decide +kernel
def t3868 : CertTree := (.advance 0 2 t12424)
theorem t3868_ok : checkTreeNode 11 72 6 [5,1,0,2,0,3,0,0,4,0] [] [] t3868 = true := by
  dsimp only [t3868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12424_ok]
  decide +kernel
def t3867 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t3867_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,0,0,4,0] [5] [] t3867 = true := by
  decide +kernel
def t3866 : CertTree := (.branch false t12417 [(2,t12418),(4,t12419),(6,t12420),(7,t12421),(8,t12422),(9,t12423)])
theorem t3866_ok : checkTreeNode 11 72 6 [4,1,0,2,0,3,0,0,0,0] [] [] t3866 = true := by
  dsimp only [t3866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12417_ok,t12418_ok,t12419_ok,t12420_ok,t12421_ok,t12422_ok,t12423_ok]
  decide +kernel
def t863 : CertTree := (.branch false t3867 [(0,t3868),(2,t3869),(4,t3870),(6,t3871),(7,t3872),(9,t3873)])
theorem t863_ok : checkTreeNode 11 72 5 [0,1,0,2,0,3,0,0,4,0] [] [] t863 = true := by
  dsimp only [t863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3867_ok,t3868_ok,t3869_ok,t3870_ok,t3871_ok,t3872_ok,t3873_ok]
  decide +kernel
def t862 : CertTree := (.dual 16 [(1,p 0x55529282a51cc44829068c3109),(1,p 0x55529282241cc3462904883109),(4,p 0xa929485)] [])
theorem t862_ok : checkTreeNode 11 72 5 [0,1,0,2,0,3,0,4,0,0] [] [] t862 = true := by
  decide +kernel
def t861 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t861_ok : checkTreeNode 11 72 5 [0,1,0,2,0,3,4,0,0,0] [] [] t861 = true := by
  decide +kernel
def t860 : CertTree := (.dual 9999 [(571,p 0x55555528e614728739068c310d),(858,p 0x2aaaa78e73073943863107),(285,p 0x155484203863105),(286,p 0x2a9908405),(2857,p 0x14a503)] [])
theorem t860_ok : checkTreeNode 11 72 5 [0,1,0,2,4,3,0,0,0,0] [] [] t860 = true := by
  decide +kernel
def t859 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a30a510b),(2,p 0x2aaaaa90730f18a40a5189),(2,p 0x155553c739868a5207),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t859_ok : checkTreeNode 11 72 5 [0,1,4,2,0,3,0,0,0,0] [] [] t859 = true := by
  decide +kernel
def t858 : CertTree := (.advance 0 2 t3866)
theorem t858_ok : checkTreeNode 11 72 5 [4,1,0,2,0,3,0,0,0,0] [] [] t858 = true := by
  dsimp only [t858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3866_ok]
  decide +kernel
end Pure11L72
