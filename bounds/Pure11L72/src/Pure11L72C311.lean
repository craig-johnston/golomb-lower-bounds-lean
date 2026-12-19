import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230269 : CertTree := (.conflictDup 3 6 7 10)
theorem t230269_ok : checkTreeNode 11 72 18 [6,3,10,1,15,8,4,17,5,2] [] [] t230269 = true := by
  decide +kernel
def t230268 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230268_ok : checkTreeNode 11 72 18 [6,3,10,1,15,8,4,0,5,2] [17] [] t230268 = true := by
  decide +kernel
def t229705 : CertTree := (.conflictDup 0 4 6 10)
theorem t229705_ok : checkTreeNode 11 72 17 [5,3,16,1,6,12,10,4,9,2] [] [] t229705 = true := by
  decide +kernel
def t229704 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229704_ok : checkTreeNode 11 72 17 [5,3,0,1,6,12,10,4,9,2] [16] [] t229704 = true := by
  decide +kernel
def t229703 : CertTree := (.conflictDup 1 3 6 10)
theorem t229703_ok : checkTreeNode 11 72 17 [6,3,16,1,10,14,4,8,5,2] [] [] t229703 = true := by
  decide +kernel
def t229702 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229702_ok : checkTreeNode 11 72 17 [6,3,0,1,10,14,4,8,5,2] [16] [] t229702 = true := by
  decide +kernel
def t229701 : CertTree := (.branch false t230268 [(7,t230269)])
theorem t229701_ok : checkTreeNode 11 72 17 [6,3,10,1,15,8,4,0,5,2] [] [] t229701 = true := by
  dsimp only [t229701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230268_ok,t230269_ok]
  decide +kernel
def t229700 : CertTree := (.conflictDup 1 3 6 10)
theorem t229700_ok : checkTreeNode 11 72 17 [5,3,16,1,11,14,4,6,7,2] [] [] t229700 = true := by
  decide +kernel
def t229699 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229699_ok : checkTreeNode 11 72 17 [5,3,0,1,11,14,4,6,7,2] [16] [] t229699 = true := by
  decide +kernel
def t228229 : CertTree := (.branch false t229704 [(2,t229705)])
theorem t228229_ok : checkTreeNode 11 72 16 [5,3,0,1,6,12,10,4,9,2] [] [] t228229 = true := by
  dsimp only [t228229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229704_ok,t229705_ok]
  decide +kernel
def t228228 : CertTree := (.conflictDup 2 4 7 10)
theorem t228228_ok : checkTreeNode 11 72 16 [5,3,15,1,6,11,9,4,10,2] [] [] t228228 = true := by
  decide +kernel
def t228227 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228227_ok : checkTreeNode 11 72 16 [5,3,0,1,6,11,9,4,10,2] [15] [] t228227 = true := by
  decide +kernel
def t228226 : CertTree := (.branch false t229702 [(2,t229703)])
theorem t228226_ok : checkTreeNode 11 72 16 [6,3,0,1,10,14,4,8,5,2] [] [] t228226 = true := by
  dsimp only [t228226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229702_ok,t229703_ok]
  decide +kernel
def t228225 : CertTree := (.conflictDup 0 4 7 9)
theorem t228225_ok : checkTreeNode 11 72 16 [6,3,10,1,0,8,4,15,5,2] [] [] t228225 = true := by
  decide +kernel
def t228224 : CertTree := (.advance 3 5 t229701)
theorem t228224_ok : checkTreeNode 11 72 16 [6,3,10,1,15,8,4,0,5,2] [] [] t228224 = true := by
  dsimp only [t228224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229701_ok]
  decide +kernel
def t228223 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t228223_ok : checkTreeNode 11 72 16 [6,3,10,1,0,8,4,0,5,2] [15] [] t228223 = true := by
  decide +kernel
def t228222 : CertTree := (.branch false t229699 [(2,t229700)])
theorem t228222_ok : checkTreeNode 11 72 16 [5,3,0,1,11,14,4,6,7,2] [] [] t228222 = true := by
  dsimp only [t228222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229699_ok,t229700_ok]
  decide +kernel
def t225254 : CertTree := (.advance 7 10 t228229)
theorem t225254_ok : checkTreeNode 11 72 15 [5,3,0,1,6,12,10,4,9,2] [] [] t225254 = true := by
  dsimp only [t225254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228229_ok]
  decide +kernel
def t225253 : CertTree := (.branch false t228227 [(2,t228228)])
theorem t225253_ok : checkTreeNode 11 72 15 [5,3,0,1,6,11,9,4,10,2] [] [] t225253 = true := by
  dsimp only [t225253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228227_ok,t228228_ok]
  decide +kernel
def t225252 : CertTree := (.advance 7 10 t228226)
theorem t225252_ok : checkTreeNode 11 72 15 [6,3,0,1,10,14,4,8,5,2] [] [] t225252 = true := by
  dsimp only [t225252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228226_ok]
  decide +kernel
def t225251 : CertTree := (.conflictDup 2 4 7 10)
theorem t225251_ok : checkTreeNode 11 72 15 [6,3,14,1,10,0,4,8,5,2] [] [] t225251 = true := by
  decide +kernel
def t225250 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225250_ok : checkTreeNode 11 72 15 [6,3,0,1,10,0,4,8,5,2] [14] [] t225250 = true := by
  decide +kernel
def t225249 : CertTree := (.branch false t228223 [(4,t228224),(7,t228225)])
theorem t225249_ok : checkTreeNode 11 72 15 [6,3,10,1,0,8,4,0,5,2] [] [] t225249 = true := by
  dsimp only [t225249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228223_ok,t228224_ok,t228225_ok]
  decide +kernel
def t225248 : CertTree := (.advance 7 10 t228222)
theorem t225248_ok : checkTreeNode 11 72 15 [5,3,0,1,11,14,4,6,7,2] [] [] t225248 = true := by
  dsimp only [t225248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228222_ok]
  decide +kernel
def t225247 : CertTree := (.conflictDup 2 4 7 10)
theorem t225247_ok : checkTreeNode 11 72 15 [5,3,14,1,11,0,4,6,7,2] [] [] t225247 = true := by
  decide +kernel
def t225246 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225246_ok : checkTreeNode 11 72 15 [5,3,0,1,11,0,4,6,7,2] [14] [] t225246 = true := by
  decide +kernel
def t219039 : CertTree := (.advance 6 8 t225254)
theorem t219039_ok : checkTreeNode 11 72 14 [5,3,0,1,6,12,10,4,9,2] [] [] t219039 = true := by
  dsimp only [t219039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225254_ok]
  decide +kernel
def t219038 : CertTree := (.advance 7 9 t225253)
theorem t219038_ok : checkTreeNode 11 72 14 [5,3,0,1,6,11,9,4,10,2] [] [] t219038 = true := by
  dsimp only [t219038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225253_ok]
  decide +kernel
def t219037 : CertTree := (.branch false t225250 [(2,t225251),(5,t225252)])
theorem t219037_ok : checkTreeNode 11 72 14 [6,3,0,1,10,0,4,8,5,2] [] [] t219037 = true := by
  dsimp only [t219037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225250_ok,t225251_ok,t225252_ok]
  decide +kernel
def t219036 : CertTree := (.conflictDup 4 6 7 9)
theorem t219036_ok : checkTreeNode 11 72 14 [6,3,0,1,10,8,4,13,5,2] [] [] t219036 = true := by
  decide +kernel
def t219035 : CertTree := (.conflictDup 0 3 4 7)
theorem t219035_ok : checkTreeNode 11 72 14 [6,3,13,1,10,8,4,0,5,2] [] [] t219035 = true := by
  decide +kernel
def t219034 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219034_ok : checkTreeNode 11 72 14 [6,3,0,1,10,8,4,0,5,2] [13] [] t219034 = true := by
  decide +kernel
def t219033 : CertTree := (.advance 1 4 t225249)
theorem t219033_ok : checkTreeNode 11 72 14 [6,3,10,1,0,8,4,0,5,2] [] [] t219033 = true := by
  dsimp only [t219033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225249_ok]
  decide +kernel
def t219032 : CertTree := (.branch false t225246 [(2,t225247),(5,t225248)])
theorem t219032_ok : checkTreeNode 11 72 14 [5,3,0,1,11,0,4,6,7,2] [] [] t219032 = true := by
  dsimp only [t219032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225246_ok,t225247_ok,t225248_ok]
  decide +kernel
def t219031 : CertTree := (.conflictDup 3 7 7 10)
theorem t219031_ok : checkTreeNode 11 72 14 [5,3,0,1,11,6,4,13,7,2] [] [] t219031 = true := by
  decide +kernel
def t219030 : CertTree := (.conflictDup 0 3 4 7)
theorem t219030_ok : checkTreeNode 11 72 14 [5,3,13,1,11,6,4,0,7,2] [] [] t219030 = true := by
  decide +kernel
def t219029 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219029_ok : checkTreeNode 11 72 14 [5,3,0,1,11,6,4,0,7,2] [13] [] t219029 = true := by
  decide +kernel
def t219028 : CertTree := (.conflictDup 0 4 7 9)
theorem t219028_ok : checkTreeNode 11 72 14 [5,3,11,1,0,6,4,13,7,2] [] [] t219028 = true := by
  decide +kernel
def t219027 : CertTree := (.conflictDup 0 3 4 6)
theorem t219027_ok : checkTreeNode 11 72 14 [5,3,11,1,13,6,4,0,7,2] [] [] t219027 = true := by
  decide +kernel
def t219026 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219026_ok : checkTreeNode 11 72 14 [5,3,11,1,0,6,4,0,7,2] [13] [] t219026 = true := by
  decide +kernel
def t205405 : CertTree := (.conflictDup 3 5 7 10)
theorem t205405_ok : checkTreeNode 11 72 13 [5,3,0,1,12,6,10,4,7,2] [] [] t205405 = true := by
  decide +kernel
def t205404 : CertTree := (.conflictDup 2 4 7 10)
theorem t205404_ok : checkTreeNode 11 72 13 [5,3,12,1,0,6,10,4,7,2] [] [] t205404 = true := by
  decide +kernel
def t205403 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205403_ok : checkTreeNode 11 72 13 [5,3,0,1,0,6,10,4,7,2] [12] [] t205403 = true := by
  decide +kernel
def t205402 : CertTree := (.advance 7 9 t219039)
theorem t205402_ok : checkTreeNode 11 72 13 [5,3,0,1,6,12,10,4,9,2] [] [] t205402 = true := by
  dsimp only [t205402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219039_ok]
  decide +kernel
def t205401 : CertTree := (.conflictDup 1 3 7 10)
theorem t205401_ok : checkTreeNode 11 72 13 [5,3,12,1,6,0,10,4,9,2] [] [] t205401 = true := by
  decide +kernel
def t205400 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205400_ok : checkTreeNode 11 72 13 [5,3,0,1,6,0,10,4,9,2] [12] [] t205400 = true := by
  decide +kernel
def t205399 : CertTree := (.conflictDup 4 6 6 8)
theorem t205399_ok : checkTreeNode 11 72 13 [5,3,0,1,6,10,12,4,9,2] [] [] t205399 = true := by
  decide +kernel
def t205398 : CertTree := (.conflictDup 1 3 7 10)
theorem t205398_ok : checkTreeNode 11 72 13 [5,3,12,1,6,10,0,4,9,2] [] [] t205398 = true := by
  decide +kernel
def t205397 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205397_ok : checkTreeNode 11 72 13 [5,3,0,1,6,10,0,4,9,2] [12] [] t205397 = true := by
  decide +kernel
def t205396 : CertTree := (.advance 6 8 t219038)
theorem t205396_ok : checkTreeNode 11 72 13 [5,3,0,1,6,11,9,4,10,2] [] [] t205396 = true := by
  dsimp only [t205396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219038_ok]
  decide +kernel
def t205395 : CertTree := (.advance 7 9 t219037)
theorem t205395_ok : checkTreeNode 11 72 13 [6,3,0,1,10,0,4,8,5,2] [] [] t205395 = true := by
  dsimp only [t205395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219037_ok]
  decide +kernel
def t205394 : CertTree := (.branch false t219034 [(2,t219035),(7,t219036)])
theorem t205394_ok : checkTreeNode 11 72 13 [6,3,0,1,10,8,4,0,5,2] [] [] t205394 = true := by
  dsimp only [t205394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219034_ok,t219035_ok,t219036_ok]
  decide +kernel
def t205393 : CertTree := (.advance 1 3 t219033)
theorem t205393_ok : checkTreeNode 11 72 13 [6,3,10,1,0,8,4,0,5,2] [] [] t205393 = true := by
  dsimp only [t205393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219033_ok]
  decide +kernel
def t205392 : CertTree := (.advance 7 9 t219032)
theorem t205392_ok : checkTreeNode 11 72 13 [5,3,0,1,11,0,4,6,7,2] [] [] t205392 = true := by
  dsimp only [t205392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219032_ok]
  decide +kernel
def t205391 : CertTree := (.conflictDup 4 6 7 9)
theorem t205391_ok : checkTreeNode 11 72 13 [5,3,0,1,12,6,4,11,7,2] [] [] t205391 = true := by
  decide +kernel
def t205390 : CertTree := (.conflictDup 0 3 7 10)
theorem t205390_ok : checkTreeNode 11 72 13 [5,3,12,1,0,6,4,11,7,2] [] [] t205390 = true := by
  decide +kernel
def t205389 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205389_ok : checkTreeNode 11 72 13 [5,3,0,1,0,6,4,11,7,2] [12] [] t205389 = true := by
  decide +kernel
def t205388 : CertTree := (.branch false t219029 [(2,t219030),(7,t219031)])
theorem t205388_ok : checkTreeNode 11 72 13 [5,3,0,1,11,6,4,0,7,2] [] [] t205388 = true := by
  dsimp only [t205388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219029_ok,t219030_ok,t219031_ok]
  decide +kernel
def t205387 : CertTree := (.branch false t219026 [(4,t219027),(7,t219028)])
theorem t205387_ok : checkTreeNode 11 72 13 [5,3,11,1,0,6,4,0,7,2] [] [] t205387 = true := by
  dsimp only [t205387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219026_ok,t219027_ok,t219028_ok]
  decide +kernel
def t205386 : CertTree := (.conflictDup 3 6 7 9)
theorem t205386_ok : checkTreeNode 11 72 13 [5,3,0,1,6,12,4,10,9,2] [] [] t205386 = true := by
  decide +kernel
def t205385 : CertTree := (.conflictDup 0 4 7 10)
theorem t205385_ok : checkTreeNode 11 72 13 [5,3,12,1,6,0,4,10,9,2] [] [] t205385 = true := by
  decide +kernel
def t205384 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205384_ok : checkTreeNode 11 72 13 [5,3,0,1,6,0,4,10,9,2] [12] [] t205384 = true := by
  decide +kernel
def t205383 : CertTree := (.conflictDup 3 7 7 9)
theorem t205383_ok : checkTreeNode 11 72 13 [5,3,0,1,6,10,4,12,9,2] [] [] t205383 = true := by
  decide +kernel
def t205382 : CertTree := (.conflictDup 0 3 4 7)
theorem t205382_ok : checkTreeNode 11 72 13 [5,3,12,1,6,10,4,0,9,2] [] [] t205382 = true := by
  decide +kernel
def t205381 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205381_ok : checkTreeNode 11 72 13 [5,3,0,1,6,10,4,0,9,2] [12] [] t205381 = true := by
  decide +kernel
def t180410 : CertTree := (.branch false t205403 [(2,t205404),(4,t205405)])
theorem t180410_ok : checkTreeNode 11 72 12 [5,3,0,1,0,6,10,4,7,2] [] [] t180410 = true := by
  dsimp only [t180410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205403_ok,t205404_ok,t205405_ok]
  decide +kernel
def t180409 : CertTree := (.branch false t205400 [(2,t205401),(5,t205402)])
theorem t180409_ok : checkTreeNode 11 72 12 [5,3,0,1,6,0,10,4,9,2] [] [] t180409 = true := by
  dsimp only [t180409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205400_ok,t205401_ok,t205402_ok]
  decide +kernel
def t180408 : CertTree := (.branch false t205397 [(2,t205398),(6,t205399)])
theorem t180408_ok : checkTreeNode 11 72 12 [5,3,0,1,6,10,0,4,9,2] [] [] t180408 = true := by
  dsimp only [t180408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205397_ok,t205398_ok,t205399_ok]
  decide +kernel
def t180407 : CertTree := (.advance 8 10 t205396)
theorem t180407_ok : checkTreeNode 11 72 12 [5,3,0,1,6,11,9,4,10,2] [] [] t180407 = true := by
  dsimp only [t180407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205396_ok]
  decide +kernel
def t180406 : CertTree := (.conflictDup 2 4 8 10)
theorem t180406_ok : checkTreeNode 11 72 12 [5,3,11,1,6,0,9,4,10,2] [] [] t180406 = true := by
  decide +kernel
def t180405 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180405_ok : checkTreeNode 11 72 12 [5,3,0,1,6,0,9,4,10,2] [11] [] t180405 = true := by
  decide +kernel
def t180404 : CertTree := (.conflictDup 6 8 8 10)
theorem t180404_ok : checkTreeNode 11 72 12 [5,3,0,1,6,10,9,4,11,2] [] [] t180404 = true := by
  decide +kernel
def t180403 : CertTree := (.conflictDup 0 3 5 7)
theorem t180403_ok : checkTreeNode 11 72 12 [5,3,11,1,6,10,9,4,0,2] [] [] t180403 = true := by
  decide +kernel
def t180402 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180402_ok : checkTreeNode 11 72 12 [5,3,0,1,6,10,9,4,0,2] [11] [] t180402 = true := by
  decide +kernel
def t180401 : CertTree := (.conflictDup 4 6 7 9)
theorem t180401_ok : checkTreeNode 11 72 12 [5,3,0,1,6,9,10,4,11,2] [] [] t180401 = true := by
  decide +kernel
def t180400 : CertTree := (.conflictDup 1 3 6 8)
theorem t180400_ok : checkTreeNode 11 72 12 [5,3,11,1,6,9,10,4,0,2] [] [] t180400 = true := by
  decide +kernel
def t180399 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180399_ok : checkTreeNode 11 72 12 [5,3,0,1,6,9,10,4,0,2] [11] [] t180399 = true := by
  decide +kernel
def t180398 : CertTree := (.advance 6 8 t205395)
theorem t180398_ok : checkTreeNode 11 72 12 [6,3,0,1,10,0,4,8,5,2] [] [] t180398 = true := by
  dsimp only [t180398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205395_ok]
  decide +kernel
def t180397 : CertTree := (.advance 5 7 t205394)
theorem t180397_ok : checkTreeNode 11 72 12 [6,3,0,1,10,8,4,0,5,2] [] [] t180397 = true := by
  dsimp only [t180397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205394_ok]
  decide +kernel
def t180396 : CertTree := (.advance 5 7 t205393)
theorem t180396_ok : checkTreeNode 11 72 12 [6,3,10,1,0,8,4,0,5,2] [] [] t180396 = true := by
  dsimp only [t180396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205393_ok]
  decide +kernel
def t180395 : CertTree := (.conflictDup 5 7 7 10)
theorem t180395_ok : checkTreeNode 11 72 12 [5,3,0,1,0,11,4,6,7,2] [] [] t180395 = true := by
  decide +kernel
def t180394 : CertTree := (.advance 3 5 t205392)
theorem t180394_ok : checkTreeNode 11 72 12 [5,3,0,1,11,0,4,6,7,2] [] [] t180394 = true := by
  dsimp only [t180394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205392_ok]
  decide +kernel
def t180393 : CertTree := (.conflictDup 1 4 7 10)
theorem t180393_ok : checkTreeNode 11 72 12 [5,3,11,1,0,0,4,6,7,2] [] [] t180393 = true := by
  decide +kernel
def t180392 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t180392_ok : checkTreeNode 11 72 12 [5,3,0,1,0,0,4,6,7,2] [11] [] t180392 = true := by
  decide +kernel
def t180391 : CertTree := (.branch false t205389 [(2,t205390),(4,t205391)])
theorem t180391_ok : checkTreeNode 11 72 12 [5,3,0,1,0,6,4,11,7,2] [] [] t180391 = true := by
  dsimp only [t180391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205389_ok,t205390_ok,t205391_ok]
  decide +kernel
def t180390 : CertTree := (.advance 3 5 t205388)
theorem t180390_ok : checkTreeNode 11 72 12 [5,3,0,1,11,6,4,0,7,2] [] [] t180390 = true := by
  dsimp only [t180390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205388_ok]
  decide +kernel
def t180389 : CertTree := (.advance 2 4 t205387)
theorem t180389_ok : checkTreeNode 11 72 12 [5,3,11,1,0,6,4,0,7,2] [] [] t180389 = true := by
  dsimp only [t180389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205387_ok]
  decide +kernel
def t180388 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180388_ok : checkTreeNode 11 72 12 [5,3,0,1,0,6,4,0,7,2] [11] [] t180388 = true := by
  decide +kernel
def t180387 : CertTree := (.branch false t205384 [(2,t205385),(5,t205386)])
theorem t180387_ok : checkTreeNode 11 72 12 [5,3,0,1,6,0,4,10,9,2] [] [] t180387 = true := by
  dsimp only [t180387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205384_ok,t205385_ok,t205386_ok]
  decide +kernel
def t180386 : CertTree := (.branch false t205381 [(2,t205382),(7,t205383)])
theorem t180386_ok : checkTreeNode 11 72 12 [5,3,0,1,6,10,4,0,9,2] [] [] t180386 = true := by
  dsimp only [t180386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205381_ok,t205382_ok,t205383_ok]
  decide +kernel
def t146727 : CertTree := (.advance 7 9 t180410)
theorem t146727_ok : checkTreeNode 11 72 11 [5,3,0,1,0,6,10,4,7,2] [] [] t146727 = true := by
  dsimp only [t146727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180410_ok]
  decide +kernel
def t146726 : CertTree := (.conflictDup 3 5 7 9)
theorem t146726_ok : checkTreeNode 11 72 11 [5,3,0,1,10,6,0,4,7,2] [] [] t146726 = true := by
  decide +kernel
def t146725 : CertTree := (.conflictDup 1 3 7 10)
theorem t146725_ok : checkTreeNode 11 72 11 [5,3,10,1,0,6,0,4,7,2] [] [] t146725 = true := by
  decide +kernel
def t146724 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146724_ok : checkTreeNode 11 72 11 [5,3,0,1,0,6,0,4,7,2] [10] [] t146724 = true := by
  decide +kernel
def t146723 : CertTree := (.advance 8 10 t180409)
theorem t146723_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,10,4,9,2] [] [] t146723 = true := by
  dsimp only [t146723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180409_ok]
  decide +kernel
def t146722 : CertTree := (.advance 8 10 t180408)
theorem t146722_ok : checkTreeNode 11 72 11 [5,3,0,1,6,10,0,4,9,2] [] [] t146722 = true := by
  dsimp only [t146722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180408_ok]
  decide +kernel
def t146721 : CertTree := (.conflictDup 2 4 8 10)
theorem t146721_ok : checkTreeNode 11 72 11 [5,3,10,1,6,0,0,4,9,2] [] [] t146721 = true := by
  decide +kernel
def t146720 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t146720_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,0,4,9,2] [10] [] t146720 = true := by
  decide +kernel
def t146719 : CertTree := (.branch false t180405 [(2,t180406),(5,t180407)])
theorem t146719_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,9,4,10,2] [] [] t146719 = true := by
  dsimp only [t146719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180405_ok,t180406_ok,t180407_ok]
  decide +kernel
def t146718 : CertTree := (.branch false t180402 [(2,t180403),(8,t180404)])
theorem t146718_ok : checkTreeNode 11 72 11 [5,3,0,1,6,10,9,4,0,2] [] [] t146718 = true := by
  dsimp only [t146718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180402_ok,t180403_ok,t180404_ok]
  decide +kernel
def t146717 : CertTree := (.conflictDup 1 3 6 8)
theorem t146717_ok : checkTreeNode 11 72 11 [5,3,10,1,6,0,9,4,0,2] [] [] t146717 = true := by
  decide +kernel
def t146716 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146716_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,9,4,0,2] [10] [] t146716 = true := by
  decide +kernel
def t146715 : CertTree := (.conflictDup 3 6 7 10)
theorem t146715_ok : checkTreeNode 11 72 11 [5,3,0,1,6,9,0,4,10,2] [] [] t146715 = true := by
  decide +kernel
def t146714 : CertTree := (.branch false t180399 [(2,t180400),(8,t180401)])
theorem t146714_ok : checkTreeNode 11 72 11 [5,3,0,1,6,9,10,4,0,2] [] [] t146714 = true := by
  dsimp only [t146714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180399_ok,t180400_ok,t180401_ok]
  decide +kernel
def t146713 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t146713_ok : checkTreeNode 11 72 11 [5,3,10,1,6,9,0,4,0,2] [] [] t146713 = true := by
  decide +kernel
def t146712 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146712_ok : checkTreeNode 11 72 11 [5,3,0,1,6,9,0,4,0,2] [10] [] t146712 = true := by
  decide +kernel
def t146711 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t146711_ok : checkTreeNode 11 72 11 [6,3,0,1,0,10,4,8,5,2] [] [] t146711 = true := by
  decide +kernel
def t146710 : CertTree := (.advance 3 5 t180398)
theorem t146710_ok : checkTreeNode 11 72 11 [6,3,0,1,10,0,4,8,5,2] [] [] t146710 = true := by
  dsimp only [t146710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180398_ok]
  decide +kernel
def t146709 : CertTree := (.conflictDup 1 3 7 9)
theorem t146709_ok : checkTreeNode 11 72 11 [6,3,10,1,0,0,4,8,5,2] [] [] t146709 = true := by
  decide +kernel
def t146708 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146708_ok : checkTreeNode 11 72 11 [6,3,0,1,0,0,4,8,5,2] [10] [] t146708 = true := by
  decide +kernel
def t146707 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t146707_ok : checkTreeNode 11 72 11 [6,3,0,1,0,8,4,10,5,2] [] [] t146707 = true := by
  decide +kernel
def t146706 : CertTree := (.advance 3 5 t180397)
theorem t146706_ok : checkTreeNode 11 72 11 [6,3,0,1,10,8,4,0,5,2] [] [] t146706 = true := by
  dsimp only [t146706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180397_ok]
  decide +kernel
def t146705 : CertTree := (.advance 2 4 t180396)
theorem t146705_ok : checkTreeNode 11 72 11 [6,3,10,1,0,8,4,0,5,2] [] [] t146705 = true := by
  dsimp only [t146705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180396_ok]
  decide +kernel
def t146704 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t146704_ok : checkTreeNode 11 72 11 [6,3,0,1,0,8,4,0,5,2] [10] [] t146704 = true := by
  decide +kernel
def t146703 : CertTree := (.branch false t180392 [(2,t180393),(4,t180394),(5,t180395)])
theorem t146703_ok : checkTreeNode 11 72 11 [5,3,0,1,0,0,4,6,7,2] [] [] t146703 = true := by
  dsimp only [t146703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180392_ok,t180393_ok,t180394_ok,t180395_ok]
  decide +kernel
def t146702 : CertTree := (.branch false t180388 [(2,t180389),(4,t180390),(7,t180391)])
theorem t146702_ok : checkTreeNode 11 72 11 [5,3,0,1,0,6,4,0,7,2] [] [] t146702 = true := by
  dsimp only [t146702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180388_ok,t180389_ok,t180390_ok,t180391_ok]
  decide +kernel
def t146701 : CertTree := (.advance 8 10 t180387)
theorem t146701_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,4,10,9,2] [] [] t146701 = true := by
  dsimp only [t146701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180387_ok]
  decide +kernel
def t146700 : CertTree := (.advance 8 10 t180386)
theorem t146700_ok : checkTreeNode 11 72 11 [5,3,0,1,6,10,4,0,9,2] [] [] t146700 = true := by
  dsimp only [t146700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180386_ok]
  decide +kernel
def t146699 : CertTree := (.conflictDup 2 4 8 10)
theorem t146699_ok : checkTreeNode 11 72 11 [5,3,10,1,6,0,4,0,9,2] [] [] t146699 = true := by
  decide +kernel
def t146698 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146698_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,4,0,9,2] [10] [] t146698 = true := by
  decide +kernel
def t107521 : CertTree := (.branch false t146724 [(2,t146725),(4,t146726),(6,t146727)])
theorem t107521_ok : checkTreeNode 11 72 10 [5,3,0,1,0,6,0,4,7,2] [] [] t107521 = true := by
  dsimp only [t107521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146724_ok,t146725_ok,t146726_ok,t146727_ok]
  decide +kernel
def t107520 : CertTree := (.conflictDup 6 8 8 10)
theorem t107520_ok : checkTreeNode 11 72 10 [5,3,0,1,0,6,7,4,9,2] [] [] t107520 = true := by
  decide +kernel
def t107519 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t107519_ok : checkTreeNode 11 72 10 [5,3,0,1,9,6,7,4,0,2] [] [] t107519 = true := by
  decide +kernel
def t107518 : CertTree := (.conflictDup 0 3 5 8)
theorem t107518_ok : checkTreeNode 11 72 10 [5,3,9,1,0,6,7,4,0,2] [] [] t107518 = true := by
  decide +kernel
def t107517 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107517_ok : checkTreeNode 11 72 10 [5,3,0,1,0,6,7,4,0,2] [9] [] t107517 = true := by
  decide +kernel
def t107516 : CertTree := (.branch false t146720 [(2,t146721),(5,t146722),(6,t146723)])
theorem t107516_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,0,4,9,2] [] [] t107516 = true := by
  dsimp only [t107516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146720_ok,t146721_ok,t146722_ok,t146723_ok]
  decide +kernel
def t107515 : CertTree := (.branch false t146716 [(2,t146717),(5,t146718),(8,t146719)])
theorem t107515_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,9,4,0,2] [] [] t107515 = true := by
  dsimp only [t107515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146716_ok,t146717_ok,t146718_ok,t146719_ok]
  decide +kernel
def t107514 : CertTree := (.branch false t146712 [(2,t146713),(6,t146714),(8,t146715)])
theorem t107514_ok : checkTreeNode 11 72 10 [5,3,0,1,6,9,0,4,0,2] [] [] t107514 = true := by
  dsimp only [t107514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146712_ok,t146713_ok,t146714_ok,t146715_ok]
  decide +kernel
def t107513 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t107513_ok : checkTreeNode 11 72 10 [5,3,9,1,6,0,0,4,0,2] [] [] t107513 = true := by
  decide +kernel
def t107512 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t107512_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,0,4,0,2] [9] [] t107512 = true := by
  decide +kernel
def t107511 : CertTree := (.branch false t146708 [(2,t146709),(4,t146710),(5,t146711)])
theorem t107511_ok : checkTreeNode 11 72 10 [6,3,0,1,0,0,4,8,5,2] [] [] t107511 = true := by
  dsimp only [t107511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146708_ok,t146709_ok,t146710_ok,t146711_ok]
  decide +kernel
def t107510 : CertTree := (.branch false t146704 [(2,t146705),(4,t146706),(7,t146707)])
theorem t107510_ok : checkTreeNode 11 72 10 [6,3,0,1,0,8,4,0,5,2] [] [] t107510 = true := by
  dsimp only [t107510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146704_ok,t146705_ok,t146706_ok,t146707_ok]
  decide +kernel
def t107509 : CertTree := (.advance 6 8 t146703)
theorem t107509_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,4,6,7,2] [] [] t107509 = true := by
  dsimp only [t107509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146703_ok]
  decide +kernel
def t107508 : CertTree := (.advance 5 7 t146702)
theorem t107508_ok : checkTreeNode 11 72 10 [5,3,0,1,0,6,4,0,7,2] [] [] t107508 = true := by
  dsimp only [t107508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146702_ok]
  decide +kernel
def t107507 : CertTree := (.branch false t146698 [(2,t146699),(5,t146700),(7,t146701)])
theorem t107507_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,4,0,9,2] [] [] t107507 = true := by
  dsimp only [t107507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146698_ok,t146699_ok,t146700_ok,t146701_ok]
  decide +kernel
def t107506 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t107506_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,4,9,0,2] [] [] t107506 = true := by
  decide +kernel
def t107505 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2)] [])
theorem t107505_ok : checkTreeNode 11 72 10 [5,3,0,1,6,9,4,0,0,2] [] [] t107505 = true := by
  decide +kernel
def t107504 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t107504_ok : checkTreeNode 11 72 10 [5,3,9,1,6,0,4,0,0,2] [] [] t107504 = true := by
  decide +kernel
def t107503 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107503_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,4,0,0,2] [9] [] t107503 = true := by
  decide +kernel
def t68070 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t68070_ok : checkTreeNode 11 72 9 [0,3,0,1,0,6,8,4,5,2] [] [] t68070 = true := by
  decide +kernel
def t68069 : CertTree := (.conflictDup 3 5 7 9)
theorem t68069_ok : checkTreeNode 11 72 9 [0,3,0,1,8,6,0,4,5,2] [] [] t68069 = true := by
  decide +kernel
def t68068 : CertTree := (.conflictDup 1 3 7 10)
theorem t68068_ok : checkTreeNode 11 72 9 [0,3,8,1,0,6,0,4,5,2] [] [] t68068 = true := by
  decide +kernel
def t68067 : CertTree := (.conflictDup 0 2 7 10)
theorem t68067_ok : checkTreeNode 11 72 9 [8,3,0,1,0,6,0,4,5,2] [] [] t68067 = true := by
  decide +kernel
def t68066 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68066_ok : checkTreeNode 11 72 9 [0,3,0,1,0,6,0,4,5,2] [8] [] t68066 = true := by
  decide +kernel
def t68065 : CertTree := (.conflictDup 0 2 8 10)
theorem t68065_ok : checkTreeNode 11 72 9 [7,3,0,1,5,0,0,4,8,2] [] [] t68065 = true := by
  decide +kernel
def t68064 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68064_ok : checkTreeNode 11 72 9 [7,3,0,1,5,0,8,4,0,2] [] [] t68064 = true := by
  decide +kernel
def t68063 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t68063_ok : checkTreeNode 11 72 9 [7,3,0,1,5,8,0,4,0,2] [] [] t68063 = true := by
  decide +kernel
def t68062 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68062_ok : checkTreeNode 11 72 9 [7,3,8,1,5,0,0,4,0,2] [] [] t68062 = true := by
  decide +kernel
def t68061 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68061_ok : checkTreeNode 11 72 9 [7,3,0,1,5,0,0,4,0,2] [8] [] t68061 = true := by
  decide +kernel
def t68060 : CertTree := (.advance 8 10 t107521)
theorem t68060_ok : checkTreeNode 11 72 9 [5,3,0,1,0,6,0,4,7,2] [] [] t68060 = true := by
  dsimp only [t68060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107521_ok]
  decide +kernel
def t68059 : CertTree := (.branch false t107517 [(2,t107518),(4,t107519),(8,t107520)])
theorem t68059_ok : checkTreeNode 11 72 9 [5,3,0,1,0,6,7,4,0,2] [] [] t68059 = true := by
  dsimp only [t68059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107517_ok,t107518_ok,t107519_ok,t107520_ok]
  decide +kernel
def t68058 : CertTree := (.branch false t107512 [(2,t107513),(5,t107514),(6,t107515),(8,t107516)])
theorem t68058_ok : checkTreeNode 11 72 9 [5,3,0,1,6,0,0,4,0,2] [] [] t68058 = true := by
  dsimp only [t68058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107512_ok,t107513_ok,t107514_ok,t107515_ok,t107516_ok]
  decide +kernel
def t68057 : CertTree := (.advance 0 2 t107511)
theorem t68057_ok : checkTreeNode 11 72 9 [6,3,0,1,0,0,4,8,5,2] [] [] t68057 = true := by
  dsimp only [t68057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107511_ok]
  decide +kernel
def t68056 : CertTree := (.advance 0 2 t107510)
theorem t68056_ok : checkTreeNode 11 72 9 [6,3,0,1,0,8,4,0,5,2] [] [] t68056 = true := by
  dsimp only [t68056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107510_ok]
  decide +kernel
def t68055 : CertTree := (.conflictDup 0 2 3 5)
theorem t68055_ok : checkTreeNode 11 72 9 [6,3,0,1,8,0,4,0,5,2] [] [] t68055 = true := by
  decide +kernel
def t68054 : CertTree := (.conflictDup 0 2 2 4)
theorem t68054_ok : checkTreeNode 11 72 9 [6,3,8,1,0,0,4,0,5,2] [] [] t68054 = true := by
  decide +kernel
def t68053 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68053_ok : checkTreeNode 11 72 9 [6,3,0,1,0,0,4,0,5,2] [8] [] t68053 = true := by
  decide +kernel
def t68052 : CertTree := (.advance 8 10 t107509)
theorem t68052_ok : checkTreeNode 11 72 9 [5,3,0,1,0,0,4,6,7,2] [] [] t68052 = true := by
  dsimp only [t68052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107509_ok]
  decide +kernel
def t68051 : CertTree := (.advance 8 10 t107508)
theorem t68051_ok : checkTreeNode 11 72 9 [5,3,0,1,0,6,4,0,7,2] [] [] t68051 = true := by
  dsimp only [t68051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107508_ok]
  decide +kernel
def t68050 : CertTree := (.branch false t107503 [(2,t107504),(5,t107505),(7,t107506),(8,t107507)])
theorem t68050_ok : checkTreeNode 11 72 9 [5,3,0,1,6,0,4,0,0,2] [] [] t68050 = true := by
  dsimp only [t68050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107503_ok,t107504_ok,t107505_ok,t107506_ok,t107507_ok]
  decide +kernel
def t36480 : CertTree := (.branch false t68066 [(0,t68067),(2,t68068),(4,t68069),(6,t68070)])
theorem t36480_ok : checkTreeNode 11 72 8 [0,3,0,1,0,6,0,4,5,2] [] [] t36480 = true := by
  dsimp only [t36480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68066_ok,t68067_ok,t68068_ok,t68069_ok,t68070_ok]
  decide +kernel
def t36479 : CertTree := (.conflictDup 5 7 7 10)
theorem t36479_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,7,4,6,2] [] [] t36479 = true := by
  decide +kernel
def t36478 : CertTree := (.conflictDup 3 5 8 10)
theorem t36478_ok : checkTreeNode 11 72 8 [0,3,0,1,7,5,0,4,6,2] [] [] t36478 = true := by
  decide +kernel
def t36477 : CertTree := (.conflictDup 2 4 8 10)
theorem t36477_ok : checkTreeNode 11 72 8 [0,3,7,1,0,5,0,4,6,2] [] [] t36477 = true := by
  decide +kernel
def t36476 : CertTree := (.conflictDup 0 2 7 9)
theorem t36476_ok : checkTreeNode 11 72 8 [7,3,0,1,0,5,0,4,6,2] [] [] t36476 = true := by
  decide +kernel
def t36475 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36475_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,0,4,6,2] [7] [] t36475 = true := by
  decide +kernel
def t36474 : CertTree := (.conflictDup 0 2 8 10)
theorem t36474_ok : checkTreeNode 11 72 8 [6,3,0,1,0,5,0,4,7,2] [] [] t36474 = true := by
  decide +kernel
def t36473 : CertTree := (.dual 10002 [(714,p 0x54a4a0524e29262241482c518820c2),(715,p 0x2a525029271a314824418820c2)] [])
theorem t36473_ok : checkTreeNode 11 72 8 [6,3,0,1,0,5,7,4,0,2] [] [] t36473 = true := by
  decide +kernel
def t36472 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t36472_ok : checkTreeNode 11 72 8 [6,3,0,1,7,5,0,4,0,2] [] [] t36472 = true := by
  decide +kernel
def t36471 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36471_ok : checkTreeNode 11 72 8 [6,3,7,1,0,5,0,4,0,2] [] [] t36471 = true := by
  decide +kernel
def t36470 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36470_ok : checkTreeNode 11 72 8 [6,3,0,1,0,5,0,4,0,2] [7] [] t36470 = true := by
  decide +kernel
def t36469 : CertTree := (.dual 10000 [(222,p 0x2aa90628731068a310b),(1556,p 0x2668c62863105883105),(2889,p 0x78c6305)] [])
theorem t36469_ok : checkTreeNode 11 72 8 [0,3,0,1,5,0,0,4,7,2] [] [] t36469 = true := by
  decide +kernel
def t36468 : CertTree := (.dual 9999 [(667,p 0xa94940a49c98e628731058a3109),(666,p 0xa94940a49c88e62873105883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t36468_ok : checkTreeNode 11 72 8 [0,3,0,1,5,0,7,4,0,2] [] [] t36468 = true := by
  decide +kernel
def t36467 : CertTree := (.dual 11 [(1,p 0xa94941520e610728839068c310b),(1,p 0x29290e7385),(3,p 0x129483)] [])
theorem t36467_ok : checkTreeNode 11 72 8 [0,3,0,1,5,7,0,4,0,2] [] [] t36467 = true := by
  decide +kernel
def t36466 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t36466_ok : checkTreeNode 11 72 8 [0,3,7,1,5,0,0,4,0,2] [] [] t36466 = true := by
  decide +kernel
def t36465 : CertTree := (.branch false t68061 [(2,t68062),(5,t68063),(6,t68064),(8,t68065)])
theorem t36465_ok : checkTreeNode 11 72 8 [7,3,0,1,5,0,0,4,0,2] [] [] t36465 = true := by
  dsimp only [t36465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68061_ok,t68062_ok,t68063_ok,t68064_ok,t68065_ok]
  decide +kernel
def t36464 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t36464_ok : checkTreeNode 11 72 8 [0,3,0,1,5,0,0,4,0,2] [7] [] t36464 = true := by
  decide +kernel
def t36463 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t36463_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,6,4,7,2] [] [] t36463 = true := by
  decide +kernel
def t36462 : CertTree := (.dual 10002 [(714,p 0x54a4a0524e29262241482c518820c2),(715,p 0x2a525029271a314824418820c2)] [])
theorem t36462_ok : checkTreeNode 11 72 8 [5,3,0,1,0,7,6,4,0,2] [] [] t36462 = true := by
  decide +kernel
def t36461 : CertTree := (.conflictDup 0 2 3 5)
theorem t36461_ok : checkTreeNode 11 72 8 [5,3,0,1,7,0,6,4,0,2] [] [] t36461 = true := by
  decide +kernel
def t36460 : CertTree := (.conflictDup 1 3 6 8)
theorem t36460_ok : checkTreeNode 11 72 8 [5,3,7,1,0,0,6,4,0,2] [] [] t36460 = true := by
  decide +kernel
def t36459 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t36459_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,6,4,0,2] [7] [] t36459 = true := by
  decide +kernel
def t36458 : CertTree := (.advance 0 2 t68060)
theorem t36458_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,0,4,7,2] [] [] t36458 = true := by
  dsimp only [t36458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68060_ok]
  decide +kernel
def t36457 : CertTree := (.advance 0 2 t68059)
theorem t36457_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,7,4,0,2] [] [] t36457 = true := by
  dsimp only [t36457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68059_ok]
  decide +kernel
def t36456 : CertTree := (.conflictDup 0 2 3 5)
theorem t36456_ok : checkTreeNode 11 72 8 [5,3,0,1,7,6,0,4,0,2] [] [] t36456 = true := by
  decide +kernel
def t36455 : CertTree := (.conflictDup 0 2 2 4)
theorem t36455_ok : checkTreeNode 11 72 8 [5,3,7,1,0,6,0,4,0,2] [] [] t36455 = true := by
  decide +kernel
def t36454 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36454_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,0,4,0,2] [7] [] t36454 = true := by
  decide +kernel
def t36453 : CertTree := (.advance 0 2 t68058)
theorem t36453_ok : checkTreeNode 11 72 8 [5,3,0,1,6,0,0,4,0,2] [] [] t36453 = true := by
  dsimp only [t36453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68058_ok]
  decide +kernel
def t36452 : CertTree := (.branch false t68053 [(2,t68054),(4,t68055),(5,t68056),(7,t68057)])
theorem t36452_ok : checkTreeNode 11 72 8 [6,3,0,1,0,0,4,0,5,2] [] [] t36452 = true := by
  dsimp only [t36452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68053_ok,t68054_ok,t68055_ok,t68056_ok,t68057_ok]
  decide +kernel
def t36451 : CertTree := (.advance 0 2 t68052)
theorem t36451_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,4,6,7,2] [] [] t36451 = true := by
  dsimp only [t36451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68052_ok]
  decide +kernel
def t36450 : CertTree := (.dual 7 [(1,p 0x54a4a0524e25261e39482c418820c2)] [])
theorem t36450_ok : checkTreeNode 11 72 8 [5,3,0,1,0,7,4,6,0,2] [] [] t36450 = true := by
  decide +kernel
def t36449 : CertTree := (.conflictDup 0 2 3 5)
theorem t36449_ok : checkTreeNode 11 72 8 [5,3,0,1,7,0,4,6,0,2] [] [] t36449 = true := by
  decide +kernel
def t36448 : CertTree := (.conflictDup 1 3 6 8)
theorem t36448_ok : checkTreeNode 11 72 8 [5,3,7,1,0,0,4,6,0,2] [] [] t36448 = true := by
  decide +kernel
def t36447 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t36447_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,4,6,0,2] [7] [] t36447 = true := by
  decide +kernel
def t36446 : CertTree := (.advance 0 2 t68051)
theorem t36446_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,4,0,7,2] [] [] t36446 = true := by
  dsimp only [t36446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68051_ok]
  decide +kernel
def t36445 : CertTree := (.dual 7 [(1,p 0x54a4a0524e25261e39482c418820c2)] [])
theorem t36445_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,4,7,0,2] [] [] t36445 = true := by
  decide +kernel
def t36444 : CertTree := (.conflictDup 0 2 3 5)
theorem t36444_ok : checkTreeNode 11 72 8 [5,3,0,1,7,6,4,0,0,2] [] [] t36444 = true := by
  decide +kernel
def t36443 : CertTree := (.conflictDup 1 3 5 7)
theorem t36443_ok : checkTreeNode 11 72 8 [5,3,7,1,0,6,4,0,0,2] [] [] t36443 = true := by
  decide +kernel
def t36442 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t36442_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,4,0,0,2] [7] [] t36442 = true := by
  decide +kernel
def t36441 : CertTree := (.advance 0 2 t68050)
theorem t36441_ok : checkTreeNode 11 72 8 [5,3,0,1,6,0,4,0,0,2] [] [] t36441 = true := by
  dsimp only [t36441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68050_ok]
  decide +kernel
def t16927 : CertTree := (.dual 10001 [(667,p 0x133462905883109),(666,p 0xf3462904883105),(1334,p 0x34b14a4083185),(1333,p 0x68a5285),(667,p 0xc6303)] [])
theorem t16927_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,6,4,5,2] [] [] t16927 = true := by
  decide +kernel
def t16926 : CertTree := (.advance 8 10 t36480)
theorem t16926_ok : checkTreeNode 11 72 7 [0,3,0,1,0,6,0,4,5,2] [] [] t16926 = true := by
  dsimp only [t16926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36480_ok]
  decide +kernel
def t16925 : CertTree := (.conflictDup 3 5 8 10)
theorem t16925_ok : checkTreeNode 11 72 7 [0,3,0,1,6,0,0,4,5,2] [] [] t16925 = true := by
  decide +kernel
def t16924 : CertTree := (.conflictDup 2 4 8 10)
theorem t16924_ok : checkTreeNode 11 72 7 [0,3,6,1,0,0,0,4,5,2] [] [] t16924 = true := by
  decide +kernel
def t16923 : CertTree := (.conflictDup 0 2 7 9)
theorem t16923_ok : checkTreeNode 11 72 7 [6,3,0,1,0,0,0,4,5,2] [] [] t16923 = true := by
  decide +kernel
def t16922 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t16922_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,0,4,5,2] [6] [] t16922 = true := by
  decide +kernel
def t16921 : CertTree := (.dual 10001 [(667,p 0x133462905883109),(666,p 0xf3462904883105),(1334,p 0x34b14a4083185),(1333,p 0x68a5285),(667,p 0xc6303)] [])
theorem t16921_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,5,4,6,2] [] [] t16921 = true := by
  decide +kernel
def t16920 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t16920_ok : checkTreeNode 11 72 7 [0,3,0,1,0,6,5,4,0,2] [] [] t16920 = true := by
  decide +kernel
def t16919 : CertTree := (.dual 10 [(1,p 0xa94940a49c890628831068a310b),(4,p 0x129483)] [])
theorem t16919_ok : checkTreeNode 11 72 7 [0,3,0,1,6,0,5,4,0,2] [] [] t16919 = true := by
  decide +kernel
def t16918 : CertTree := (.conflictDup 1 3 6 8)
theorem t16918_ok : checkTreeNode 11 72 7 [0,3,6,1,0,0,5,4,0,2] [] [] t16918 = true := by
  decide +kernel
def t16917 : CertTree := (.conflictDup 0 2 6 8)
theorem t16917_ok : checkTreeNode 11 72 7 [6,3,0,1,0,0,5,4,0,2] [] [] t16917 = true := by
  decide +kernel
def t16916 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t16916_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,5,4,0,2] [6] [] t16916 = true := by
  decide +kernel
def t16915 : CertTree := (.branch false t36475 [(0,t36476),(2,t36477),(4,t36478),(6,t36479)])
theorem t16915_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,0,4,6,2] [] [] t16915 = true := by
  dsimp only [t16915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36475_ok,t36476_ok,t36477_ok,t36478_ok,t36479_ok]
  decide +kernel
def t16914 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t16914_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,6,4,0,2] [] [] t16914 = true := by
  decide +kernel
def t16913 : CertTree := (.dual 10 [(1,p 0xa94941520e610728839068a310b),(4,p 0x129483)] [])
theorem t16913_ok : checkTreeNode 11 72 7 [0,3,0,1,6,5,0,4,0,2] [] [] t16913 = true := by
  decide +kernel
def t16912 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16912_ok : checkTreeNode 11 72 7 [0,3,6,1,0,5,0,4,0,2] [] [] t16912 = true := by
  decide +kernel
def t16911 : CertTree := (.branch false t36470 [(2,t36471),(4,t36472),(6,t36473),(8,t36474)])
theorem t16911_ok : checkTreeNode 11 72 7 [6,3,0,1,0,5,0,4,0,2] [] [] t16911 = true := by
  dsimp only [t16911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36470_ok,t36471_ok,t36472_ok,t36473_ok,t36474_ok]
  decide +kernel
def t16910 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16910_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,0,4,0,2] [6] [] t16910 = true := by
  decide +kernel
def t16909 : CertTree := (.branch false t36464 [(0,t36465),(2,t36466),(5,t36467),(6,t36468),(8,t36469)])
theorem t16909_ok : checkTreeNode 11 72 7 [0,3,0,1,5,0,0,4,0,2] [] [] t16909 = true := by
  dsimp only [t16909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36464_ok,t36465_ok,t36466_ok,t36467_ok,t36468_ok,t36469_ok]
  decide +kernel
def t16908 : CertTree := (.conflictDup 0 2 8 10)
theorem t16908_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,0,4,6,2] [] [] t16908 = true := by
  decide +kernel
def t16907 : CertTree := (.branch false t36459 [(2,t36460),(4,t36461),(5,t36462),(8,t36463)])
theorem t16907_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,6,4,0,2] [] [] t16907 = true := by
  dsimp only [t16907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36459_ok,t36460_ok,t36461_ok,t36462_ok,t36463_ok]
  decide +kernel
def t16906 : CertTree := (.branch false t36454 [(2,t36455),(4,t36456),(6,t36457),(8,t36458)])
theorem t16906_ok : checkTreeNode 11 72 7 [5,3,0,1,0,6,0,4,0,2] [] [] t16906 = true := by
  dsimp only [t16906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36454_ok,t36455_ok,t36456_ok,t36457_ok,t36458_ok]
  decide +kernel
def t16905 : CertTree := (.advance 3 5 t36453)
theorem t16905_ok : checkTreeNode 11 72 7 [5,3,0,1,6,0,0,4,0,2] [] [] t16905 = true := by
  dsimp only [t16905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36453_ok]
  decide +kernel
def t16904 : CertTree := (.dual 10000 [(1111,p 0x2a525044f3452902946),(1111,p 0x54a4a089e314a),(1111,p 0x94a479a294a),(2223,p 0x79a294a)] [])
theorem t16904_ok : checkTreeNode 11 72 7 [5,3,6,1,0,0,0,4,0,2] [] [] t16904 = true := by
  decide +kernel
def t16903 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16903_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,0,4,0,2] [6] [] t16903 = true := by
  decide +kernel
def t16902 : CertTree := (.dual 10001 [(667,p 0x133462905883109),(666,p 0xf3462904883105),(1334,p 0x34b14a4083185),(1333,p 0x68a5285),(667,p 0xc6303)] [])
theorem t16902_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,4,6,5,2] [] [] t16902 = true := by
  decide +kernel
def t16901 : CertTree := (.dual 10000 [(1111,p 0x54a41c520c3c729068a3109),(5556,p 0x3)] [])
theorem t16901_ok : checkTreeNode 11 72 7 [0,3,0,1,0,6,4,0,5,2] [] [] t16901 = true := by
  decide +kernel
def t16900 : CertTree := (.conflictDup 3 5 8 10)
theorem t16900_ok : checkTreeNode 11 72 7 [0,3,0,1,6,0,4,0,5,2] [] [] t16900 = true := by
  decide +kernel
def t16899 : CertTree := (.conflictDup 2 4 8 10)
theorem t16899_ok : checkTreeNode 11 72 7 [0,3,6,1,0,0,4,0,5,2] [] [] t16899 = true := by
  decide +kernel
def t16898 : CertTree := (.advance 8 10 t36452)
theorem t16898_ok : checkTreeNode 11 72 7 [6,3,0,1,0,0,4,0,5,2] [] [] t16898 = true := by
  dsimp only [t16898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36452_ok]
  decide +kernel
def t16897 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t16897_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,4,0,5,2] [6] [] t16897 = true := by
  decide +kernel
def t16896 : CertTree := (.dual 10001 [(667,p 0x133462905883109),(666,p 0xf3462904883105),(1334,p 0x34b14a4083185),(1333,p 0x68a5285),(667,p 0xc6303)] [])
theorem t16896_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,4,5,6,2] [] [] t16896 = true := by
  decide +kernel
def t16895 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t16895_ok : checkTreeNode 11 72 7 [0,3,0,1,0,6,4,5,0,2] [] [] t16895 = true := by
  decide +kernel
def t16894 : CertTree := (.dual 10 [(1,p 0xa94940a49c890628831068a310b),(4,p 0x129483)] [])
theorem t16894_ok : checkTreeNode 11 72 7 [0,3,0,1,6,0,4,5,0,2] [] [] t16894 = true := by
  decide +kernel
def t16893 : CertTree := (.conflictDup 1 3 6 8)
theorem t16893_ok : checkTreeNode 11 72 7 [0,3,6,1,0,0,4,5,0,2] [] [] t16893 = true := by
  decide +kernel
def t16892 : CertTree := (.conflictDup 0 2 6 8)
theorem t16892_ok : checkTreeNode 11 72 7 [6,3,0,1,0,0,4,5,0,2] [] [] t16892 = true := by
  decide +kernel
def t16891 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t16891_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,4,5,0,2] [6] [] t16891 = true := by
  decide +kernel
def t16890 : CertTree := (.dual 10000 [(1111,p 0x54a41c520c3c729068a3109),(5556,p 0x3)] [])
theorem t16890_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,4,0,6,2] [] [] t16890 = true := by
  decide +kernel
def t16889 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t16889_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,4,6,0,2] [] [] t16889 = true := by
  decide +kernel
def t16888 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t16888_ok : checkTreeNode 11 72 7 [0,3,0,1,6,5,4,0,0,2] [] [] t16888 = true := by
  decide +kernel
def t16887 : CertTree := (.conflictDup 1 3 5 7)
theorem t16887_ok : checkTreeNode 11 72 7 [0,3,6,1,0,5,4,0,0,2] [] [] t16887 = true := by
  decide +kernel
def t16886 : CertTree := (.conflictDup 0 2 5 7)
theorem t16886_ok : checkTreeNode 11 72 7 [6,3,0,1,0,5,4,0,0,2] [] [] t16886 = true := by
  decide +kernel
def t16885 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t16885_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,4,0,0,2] [6] [] t16885 = true := by
  decide +kernel
def t16884 : CertTree := (.conflictDup 0 2 8 10)
theorem t16884_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,4,0,6,2] [] [] t16884 = true := by
  decide +kernel
def t16883 : CertTree := (.branch false t36447 [(2,t36448),(4,t36449),(5,t36450),(8,t36451)])
theorem t16883_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,4,6,0,2] [] [] t16883 = true := by
  dsimp only [t16883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36447_ok,t36448_ok,t36449_ok,t36450_ok,t36451_ok]
  decide +kernel
def t16882 : CertTree := (.branch false t36442 [(2,t36443),(4,t36444),(7,t36445),(8,t36446)])
theorem t16882_ok : checkTreeNode 11 72 7 [5,3,0,1,0,6,4,0,0,2] [] [] t16882 = true := by
  dsimp only [t16882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36442_ok,t36443_ok,t36444_ok,t36445_ok,t36446_ok]
  decide +kernel
def t16881 : CertTree := (.advance 3 5 t36441)
theorem t16881_ok : checkTreeNode 11 72 7 [5,3,0,1,6,0,4,0,0,2] [] [] t16881 = true := by
  dsimp only [t16881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36441_ok]
  decide +kernel
def t16880 : CertTree := (.dual 16 [(2,p 0x55529072278a520528c2944),(1,p 0x55121071e394a),(1,p 0x29291e294a)] [])
theorem t16880_ok : checkTreeNode 11 72 7 [5,3,6,1,0,0,4,0,0,2] [] [] t16880 = true := by
  decide +kernel
def t16879 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t16879_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,4,0,0,2] [6] [] t16879 = true := by
  decide +kernel
def t5972 : CertTree := (.branch false t16922 [(0,t16923),(2,t16924),(4,t16925),(5,t16926),(6,t16927)])
theorem t5972_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,4,5,2] [] [] t5972 = true := by
  dsimp only [t5972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16922_ok,t16923_ok,t16924_ok,t16925_ok,t16926_ok,t16927_ok]
  decide +kernel
def t5971 : CertTree := (.branch false t16916 [(0,t16917),(2,t16918),(4,t16919),(5,t16920),(8,t16921)])
theorem t5971_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,5,4,0,2] [] [] t5971 = true := by
  dsimp only [t5971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16916_ok,t16917_ok,t16918_ok,t16919_ok,t16920_ok,t16921_ok]
  decide +kernel
def t5970 : CertTree := (.branch false t16910 [(0,t16911),(2,t16912),(4,t16913),(6,t16914),(8,t16915)])
theorem t5970_ok : checkTreeNode 11 72 6 [0,3,0,1,0,5,0,4,0,2] [] [] t5970 = true := by
  dsimp only [t5970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16910_ok,t16911_ok,t16912_ok,t16913_ok,t16914_ok,t16915_ok]
  decide +kernel
def t5969 : CertTree := (.advance 3 5 t16909)
theorem t5969_ok : checkTreeNode 11 72 6 [0,3,0,1,5,0,0,4,0,2] [] [] t5969 = true := by
  dsimp only [t5969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16909_ok]
  decide +kernel
def t5968 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5968_ok : checkTreeNode 11 72 6 [0,3,5,1,0,0,0,4,0,2] [] [] t5968 = true := by
  decide +kernel
def t5967 : CertTree := (.branch false t16903 [(2,t16904),(4,t16905),(5,t16906),(6,t16907),(8,t16908)])
theorem t5967_ok : checkTreeNode 11 72 6 [5,3,0,1,0,0,0,4,0,2] [] [] t5967 = true := by
  dsimp only [t5967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16903_ok,t16904_ok,t16905_ok,t16906_ok,t16907_ok,t16908_ok]
  decide +kernel
def t5966 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5966_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,4,0,2] [5] [] t5966 = true := by
  decide +kernel
def t5965 : CertTree := (.branch false t16897 [(0,t16898),(2,t16899),(4,t16900),(5,t16901),(7,t16902)])
theorem t5965_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,4,0,5,2] [] [] t5965 = true := by
  dsimp only [t5965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16897_ok,t16898_ok,t16899_ok,t16900_ok,t16901_ok,t16902_ok]
  decide +kernel
def t5964 : CertTree := (.branch false t16891 [(0,t16892),(2,t16893),(4,t16894),(5,t16895),(8,t16896)])
theorem t5964_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,4,5,0,2] [] [] t5964 = true := by
  dsimp only [t5964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16891_ok,t16892_ok,t16893_ok,t16894_ok,t16895_ok,t16896_ok]
  decide +kernel
def t5963 : CertTree := (.branch false t16885 [(0,t16886),(2,t16887),(4,t16888),(7,t16889),(8,t16890)])
theorem t5963_ok : checkTreeNode 11 72 6 [0,3,0,1,0,5,4,0,0,2] [] [] t5963 = true := by
  dsimp only [t5963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16885_ok,t16886_ok,t16887_ok,t16888_ok,t16889_ok,t16890_ok]
  decide +kernel
def t5962 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t5962_ok : checkTreeNode 11 72 6 [0,3,0,1,5,0,4,0,0,2] [] [] t5962 = true := by
  decide +kernel
def t5961 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e394814a30a5109),(666,p 0xaaa520e44f1ca40a5189),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t5961_ok : checkTreeNode 11 72 6 [0,3,5,1,0,0,4,0,0,2] [] [] t5961 = true := by
  decide +kernel
def t5960 : CertTree := (.branch false t16879 [(2,t16880),(4,t16881),(5,t16882),(7,t16883),(8,t16884)])
theorem t5960_ok : checkTreeNode 11 72 6 [5,3,0,1,0,0,4,0,0,2] [] [] t5960 = true := by
  dsimp only [t5960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16879_ok,t16880_ok,t16881_ok,t16882_ok,t16883_ok,t16884_ok]
  decide +kernel
def t5959 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t5959_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,4,0,0,2] [5] [] t5959 = true := by
  decide +kernel
def t1648 : CertTree := (.branch false t5966 [(0,t5967),(2,t5968),(4,t5969),(5,t5970),(6,t5971),(8,t5972)])
theorem t1648_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,4,0,2] [] [] t1648 = true := by
  dsimp only [t1648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5966_ok,t5967_ok,t5968_ok,t5969_ok,t5970_ok,t5971_ok,t5972_ok]
  decide +kernel
def t1647 : CertTree := (.branch false t5959 [(0,t5960),(2,t5961),(4,t5962),(5,t5963),(7,t5964),(8,t5965)])
theorem t1647_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,4,0,0,2] [] [] t1647 = true := by
  dsimp only [t1647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5959_ok,t5960_ok,t5961_ok,t5962_ok,t5963_ok,t5964_ok,t5965_ok]
  decide +kernel
end Pure11L72
