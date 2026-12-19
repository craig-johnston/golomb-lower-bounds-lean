import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228689 : CertTree := (.conflictDup 1 3 7 10)
theorem t228689_ok : checkTreeNode 11 72 17 [1,6,16,4,9,2,10,14,3,5] [] [] t228689 = true := by
  decide +kernel
def t228688 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t228688_ok : checkTreeNode 11 72 17 [1,6,0,4,9,2,10,14,3,5] [16] [] t228688 = true := by
  decide +kernel
def t226208 : CertTree := (.conflictDup 1 4 7 10)
theorem t226208_ok : checkTreeNode 11 72 16 [1,6,13,4,10,2,9,15,3,5] [] [] t226208 = true := by
  decide +kernel
def t226207 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226207_ok : checkTreeNode 11 72 16 [1,6,13,4,10,2,9,0,3,5] [15] [] t226207 = true := by
  decide +kernel
def t226206 : CertTree := (.branch false t228688 [(2,t228689)])
theorem t226206_ok : checkTreeNode 11 72 16 [1,6,0,4,9,2,10,14,3,5] [] [] t226206 = true := by
  dsimp only [t226206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228688_ok,t228689_ok]
  decide +kernel
def t221210 : CertTree := (.branch false t226207 [(7,t226208)])
theorem t221210_ok : checkTreeNode 11 72 15 [1,6,13,4,10,2,9,0,3,5] [] [] t221210 = true := by
  dsimp only [t221210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226207_ok,t226208_ok]
  decide +kernel
def t221209 : CertTree := (.advance 3 6 t226206)
theorem t221209_ok : checkTreeNode 11 72 15 [1,6,0,4,9,2,10,14,3,5] [] [] t221209 = true := by
  dsimp only [t221209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226206_ok]
  decide +kernel
def t221208 : CertTree := (.conflictDup 0 3 4 7)
theorem t221208_ok : checkTreeNode 11 72 15 [1,6,14,4,9,2,10,0,3,5] [] [] t221208 = true := by
  decide +kernel
def t221207 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t221207_ok : checkTreeNode 11 72 15 [1,6,0,4,9,2,10,0,3,5] [14] [] t221207 = true := by
  decide +kernel
def t209717 : CertTree := (.conflictDup 1 4 7 10)
theorem t209717_ok : checkTreeNode 11 72 14 [1,11,6,4,0,2,7,13,3,5] [] [] t209717 = true := by
  decide +kernel
def t209716 : CertTree := (.conflictDup 0 4 4 7)
theorem t209716_ok : checkTreeNode 11 72 14 [1,11,6,4,13,2,7,0,3,5] [] [] t209716 = true := by
  decide +kernel
def t209715 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209715_ok : checkTreeNode 11 72 14 [1,11,6,4,0,2,7,0,3,5] [13] [] t209715 = true := by
  decide +kernel
def t209714 : CertTree := (.conflictDup 4 7 7 10)
theorem t209714_ok : checkTreeNode 11 72 14 [1,6,0,4,10,2,9,13,3,5] [] [] t209714 = true := by
  decide +kernel
def t209713 : CertTree := (.advance 3 5 t221210)
theorem t209713_ok : checkTreeNode 11 72 14 [1,6,13,4,10,2,9,0,3,5] [] [] t209713 = true := by
  dsimp only [t209713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221210_ok]
  decide +kernel
def t209712 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209712_ok : checkTreeNode 11 72 14 [1,6,0,4,10,2,9,0,3,5] [13] [] t209712 = true := by
  decide +kernel
def t209711 : CertTree := (.branch false t221207 [(2,t221208),(7,t221209)])
theorem t209711_ok : checkTreeNode 11 72 14 [1,6,0,4,9,2,10,0,3,5] [] [] t209711 = true := by
  dsimp only [t209711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221207_ok,t221208_ok,t221209_ok]
  decide +kernel
def t209710 : CertTree := (.conflictDup 1 4 7 10)
theorem t209710_ok : checkTreeNode 11 72 14 [1,10,8,4,0,2,5,13,3,6] [] [] t209710 = true := by
  decide +kernel
def t209709 : CertTree := (.conflictDup 0 3 3 6)
theorem t209709_ok : checkTreeNode 11 72 14 [1,10,8,4,13,2,5,0,3,6] [] [] t209709 = true := by
  decide +kernel
def t209708 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209708_ok : checkTreeNode 11 72 14 [1,10,8,4,0,2,5,0,3,6] [13] [] t209708 = true := by
  decide +kernel
def t187455 : CertTree := (.branch false t209715 [(4,t209716),(7,t209717)])
theorem t187455_ok : checkTreeNode 11 72 13 [1,11,6,4,0,2,7,0,3,5] [] [] t187455 = true := by
  dsimp only [t187455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209715_ok,t209716_ok,t209717_ok]
  decide +kernel
def t187454 : CertTree := (.conflictDup 3 6 7 10)
theorem t187454_ok : checkTreeNode 11 72 13 [1,6,0,4,12,2,9,10,3,5] [] [] t187454 = true := by
  decide +kernel
def t187453 : CertTree := (.conflictDup 1 3 7 10)
theorem t187453_ok : checkTreeNode 11 72 13 [1,6,12,4,0,2,9,10,3,5] [] [] t187453 = true := by
  decide +kernel
def t187452 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187452_ok : checkTreeNode 11 72 13 [1,6,0,4,0,2,9,10,3,5] [12] [] t187452 = true := by
  decide +kernel
def t187451 : CertTree := (.branch false t209712 [(2,t209713),(7,t209714)])
theorem t187451_ok : checkTreeNode 11 72 13 [1,6,0,4,10,2,9,0,3,5] [] [] t187451 = true := by
  dsimp only [t187451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209712_ok,t209713_ok,t209714_ok]
  decide +kernel
def t187450 : CertTree := (.conflictDup 1 4 7 10)
theorem t187450_ok : checkTreeNode 11 72 13 [1,6,10,4,0,2,9,12,3,5] [] [] t187450 = true := by
  decide +kernel
def t187449 : CertTree := (.conflictDup 2 4 4 6)
theorem t187449_ok : checkTreeNode 11 72 13 [1,6,10,4,12,2,9,0,3,5] [] [] t187449 = true := by
  decide +kernel
def t187448 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t187448_ok : checkTreeNode 11 72 13 [1,6,10,4,0,2,9,0,3,5] [12] [] t187448 = true := by
  decide +kernel
def t187447 : CertTree := (.advance 3 5 t209711)
theorem t187447_ok : checkTreeNode 11 72 13 [1,6,0,4,9,2,10,0,3,5] [] [] t187447 = true := by
  dsimp only [t187447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209711_ok]
  decide +kernel
def t187446 : CertTree := (.branch false t209708 [(4,t209709),(7,t209710)])
theorem t187446_ok : checkTreeNode 11 72 13 [1,10,8,4,0,2,5,0,3,6] [] [] t187446 = true := by
  dsimp only [t187446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209708_ok,t209709_ok,t209710_ok]
  decide +kernel
def t187445 : CertTree := (.conflictDup 1 3 7 9)
theorem t187445_ok : checkTreeNode 11 72 13 [1,5,10,4,0,2,7,12,3,8] [] [] t187445 = true := by
  decide +kernel
def t187444 : CertTree := (.conflictDup 2 4 4 6)
theorem t187444_ok : checkTreeNode 11 72 13 [1,5,10,4,12,2,7,0,3,8] [] [] t187444 = true := by
  decide +kernel
def t187443 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t187443_ok : checkTreeNode 11 72 13 [1,5,10,4,0,2,7,0,3,8] [12] [] t187443 = true := by
  decide +kernel
def t156532 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t156532_ok : checkTreeNode 11 72 12 [1,0,6,4,0,2,7,11,3,5] [] [] t156532 = true := by
  decide +kernel
def t156531 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t156531_ok : checkTreeNode 11 72 12 [1,0,6,4,11,2,7,0,3,5] [] [] t156531 = true := by
  decide +kernel
def t156530 : CertTree := (.advance 0 2 t187455)
theorem t156530_ok : checkTreeNode 11 72 12 [1,11,6,4,0,2,7,0,3,5] [] [] t156530 = true := by
  dsimp only [t156530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187455_ok]
  decide +kernel
def t156529 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156529_ok : checkTreeNode 11 72 12 [1,0,6,4,0,2,7,0,3,5] [11] [] t156529 = true := by
  decide +kernel
def t156528 : CertTree := (.branch false t187452 [(2,t187453),(4,t187454)])
theorem t156528_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,9,10,3,5] [] [] t156528 = true := by
  dsimp only [t156528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187452_ok,t187453_ok,t187454_ok]
  decide +kernel
def t156527 : CertTree := (.advance 4 6 t187451)
theorem t156527_ok : checkTreeNode 11 72 12 [1,6,0,4,10,2,9,0,3,5] [] [] t156527 = true := by
  dsimp only [t156527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187451_ok]
  decide +kernel
def t156526 : CertTree := (.branch false t187448 [(4,t187449),(7,t187450)])
theorem t156526_ok : checkTreeNode 11 72 12 [1,6,10,4,0,2,9,0,3,5] [] [] t156526 = true := by
  dsimp only [t156526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187448_ok,t187449_ok,t187450_ok]
  decide +kernel
def t156525 : CertTree := (.advance 5 7 t187447)
theorem t156525_ok : checkTreeNode 11 72 12 [1,6,0,4,9,2,10,0,3,5] [] [] t156525 = true := by
  dsimp only [t156525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187447_ok]
  decide +kernel
def t156524 : CertTree := (.conflictDup 1 4 7 10)
theorem t156524_ok : checkTreeNode 11 72 12 [1,6,9,4,0,2,10,11,3,5] [] [] t156524 = true := by
  decide +kernel
def t156523 : CertTree := (.conflictDup 2 4 4 6)
theorem t156523_ok : checkTreeNode 11 72 12 [1,6,9,4,11,2,10,0,3,5] [] [] t156523 = true := by
  decide +kernel
def t156522 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156522_ok : checkTreeNode 11 72 12 [1,6,9,4,0,2,10,0,3,5] [11] [] t156522 = true := by
  decide +kernel
def t156521 : CertTree := (.advance 2 4 t187446)
theorem t156521_ok : checkTreeNode 11 72 12 [1,10,8,4,0,2,5,0,3,6] [] [] t156521 = true := by
  dsimp only [t156521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187446_ok]
  decide +kernel
def t156520 : CertTree := (.branch false t187443 [(4,t187444),(7,t187445)])
theorem t156520_ok : checkTreeNode 11 72 12 [1,5,10,4,0,2,7,0,3,8] [] [] t156520 = true := by
  dsimp only [t156520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187443_ok,t187444_ok,t187445_ok]
  decide +kernel
def t119410 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t119410_ok : checkTreeNode 11 72 11 [1,0,7,4,0,2,10,6,3,5] [] [] t119410 = true := by
  decide +kernel
def t119409 : CertTree := (.conflictDup 3 5 7 10)
theorem t119409_ok : checkTreeNode 11 72 11 [1,0,7,4,10,2,0,6,3,5] [] [] t119409 = true := by
  decide +kernel
def t119408 : CertTree := (.conflictDup 0 2 2 4)
theorem t119408_ok : checkTreeNode 11 72 11 [1,10,7,4,0,2,0,6,3,5] [] [] t119408 = true := by
  decide +kernel
def t119407 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119407_ok : checkTreeNode 11 72 11 [1,0,7,4,0,2,0,6,3,5] [10] [] t119407 = true := by
  decide +kernel
def t119406 : CertTree := (.branch false t156529 [(1,t156530),(4,t156531),(7,t156532)])
theorem t119406_ok : checkTreeNode 11 72 11 [1,0,6,4,0,2,7,0,3,5] [] [] t119406 = true := by
  dsimp only [t119406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156529_ok,t156530_ok,t156531_ok,t156532_ok]
  decide +kernel
def t119405 : CertTree := (.conflictDup 5 7 7 9)
theorem t119405_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,10,9,3,5] [] [] t119405 = true := by
  decide +kernel
def t119404 : CertTree := (.conflictDup 4 6 7 9)
theorem t119404_ok : checkTreeNode 11 72 11 [1,6,0,4,10,2,0,9,3,5] [] [] t119404 = true := by
  decide +kernel
def t119403 : CertTree := (.conflictDup 0 3 7 10)
theorem t119403_ok : checkTreeNode 11 72 11 [1,6,10,4,0,2,0,9,3,5] [] [] t119403 = true := by
  decide +kernel
def t119402 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t119402_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,0,9,3,5] [10] [] t119402 = true := by
  decide +kernel
def t119401 : CertTree := (.advance 5 7 t156528)
theorem t119401_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,9,10,3,5] [] [] t119401 = true := by
  dsimp only [t119401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156528_ok]
  decide +kernel
def t119400 : CertTree := (.advance 5 7 t156527)
theorem t119400_ok : checkTreeNode 11 72 11 [1,6,0,4,10,2,9,0,3,5] [] [] t119400 = true := by
  dsimp only [t119400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156527_ok]
  decide +kernel
def t119399 : CertTree := (.advance 5 7 t156526)
theorem t119399_ok : checkTreeNode 11 72 11 [1,6,10,4,0,2,9,0,3,5] [] [] t119399 = true := by
  dsimp only [t119399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156526_ok]
  decide +kernel
def t119398 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119398_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,9,0,3,5] [10] [] t119398 = true := by
  decide +kernel
def t119397 : CertTree := (.conflictDup 3 5 7 9)
theorem t119397_ok : checkTreeNode 11 72 11 [1,6,0,4,9,2,0,10,3,5] [] [] t119397 = true := by
  decide +kernel
def t119396 : CertTree := (.advance 4 6 t156525)
theorem t119396_ok : checkTreeNode 11 72 11 [1,6,0,4,9,2,10,0,3,5] [] [] t119396 = true := by
  dsimp only [t119396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156525_ok]
  decide +kernel
def t119395 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t119395_ok : checkTreeNode 11 72 11 [1,6,10,4,9,2,0,0,3,5] [] [] t119395 = true := by
  decide +kernel
def t119394 : CertTree := (.dual 9 [(1,p 0x2a990730739439c82c418820c2),(1,p 0x153c739820c6)] [])
theorem t119394_ok : checkTreeNode 11 72 11 [1,6,0,4,9,2,0,0,3,5] [10] [] t119394 = true := by
  decide +kernel
def t119393 : CertTree := (.conflictDup 2 4 7 9)
theorem t119393_ok : checkTreeNode 11 72 11 [1,6,9,4,0,2,0,10,3,5] [] [] t119393 = true := by
  decide +kernel
def t119392 : CertTree := (.branch false t156522 [(4,t156523),(7,t156524)])
theorem t119392_ok : checkTreeNode 11 72 11 [1,6,9,4,0,2,10,0,3,5] [] [] t119392 = true := by
  dsimp only [t119392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156522_ok,t156523_ok,t156524_ok]
  decide +kernel
def t119391 : CertTree := (.conflictDup 0 3 3 6)
theorem t119391_ok : checkTreeNode 11 72 11 [1,6,9,4,10,2,0,0,3,5] [] [] t119391 = true := by
  decide +kernel
def t119390 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t119390_ok : checkTreeNode 11 72 11 [1,6,9,4,0,2,0,0,3,5] [10] [] t119390 = true := by
  decide +kernel
def t119389 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119389_ok : checkTreeNode 11 72 11 [1,0,7,4,0,2,10,5,3,6] [] [] t119389 = true := by
  decide +kernel
def t119388 : CertTree := (.conflictDup 3 5 7 10)
theorem t119388_ok : checkTreeNode 11 72 11 [1,0,7,4,10,2,0,5,3,6] [] [] t119388 = true := by
  decide +kernel
def t119387 : CertTree := (.conflictDup 0 2 2 4)
theorem t119387_ok : checkTreeNode 11 72 11 [1,10,7,4,0,2,0,5,3,6] [] [] t119387 = true := by
  decide +kernel
def t119386 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119386_ok : checkTreeNode 11 72 11 [1,0,7,4,0,2,0,5,3,6] [10] [] t119386 = true := by
  decide +kernel
def t119385 : CertTree := (.conflictDup 5 7 8 10)
theorem t119385_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,10,5,3,9] [] [] t119385 = true := by
  decide +kernel
def t119384 : CertTree := (.conflictDup 4 6 8 10)
theorem t119384_ok : checkTreeNode 11 72 11 [1,6,0,4,10,2,0,5,3,9] [] [] t119384 = true := by
  decide +kernel
def t119383 : CertTree := (.conflictDup 0 3 7 10)
theorem t119383_ok : checkTreeNode 11 72 11 [1,6,10,4,0,2,0,5,3,9] [] [] t119383 = true := by
  decide +kernel
def t119382 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119382_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,0,5,3,9] [10] [] t119382 = true := by
  decide +kernel
def t119381 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119381_ok : checkTreeNode 11 72 11 [1,0,8,4,0,2,5,10,3,6] [] [] t119381 = true := by
  decide +kernel
def t119380 : CertTree := (.conflictDup 2 4 4 6)
theorem t119380_ok : checkTreeNode 11 72 11 [1,0,8,4,10,2,5,0,3,6] [] [] t119380 = true := by
  decide +kernel
def t119379 : CertTree := (.advance 0 2 t156521)
theorem t119379_ok : checkTreeNode 11 72 11 [1,10,8,4,0,2,5,0,3,6] [] [] t119379 = true := by
  dsimp only [t119379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156521_ok]
  decide +kernel
def t119378 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119378_ok : checkTreeNode 11 72 11 [1,0,8,4,0,2,5,0,3,6] [10] [] t119378 = true := by
  decide +kernel
def t119377 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119377_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,7,10,3,8] [] [] t119377 = true := by
  decide +kernel
def t119376 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t119376_ok : checkTreeNode 11 72 11 [1,5,0,4,10,2,7,0,3,8] [] [] t119376 = true := by
  decide +kernel
def t119375 : CertTree := (.advance 8 10 t156520)
theorem t119375_ok : checkTreeNode 11 72 11 [1,5,10,4,0,2,7,0,3,8] [] [] t119375 = true := by
  dsimp only [t119375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156520_ok]
  decide +kernel
def t119374 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t119374_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,7,0,3,8] [10] [] t119374 = true := by
  decide +kernel
def t80959 : CertTree := (.branch false t119407 [(1,t119408),(4,t119409),(6,t119410)])
theorem t80959_ok : checkTreeNode 11 72 10 [1,0,7,4,0,2,0,6,3,5] [] [] t80959 = true := by
  dsimp only [t80959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119407_ok,t119408_ok,t119409_ok,t119410_ok]
  decide +kernel
def t80958 : CertTree := (.advance 2 4 t119406)
theorem t80958_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,7,0,3,5] [] [] t80958 = true := by
  dsimp only [t80958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119406_ok]
  decide +kernel
def t80957 : CertTree := (.branch false t119402 [(2,t119403),(4,t119404),(6,t119405)])
theorem t80957_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,9,3,5] [] [] t80957 = true := by
  dsimp only [t80957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119402_ok,t119403_ok,t119404_ok,t119405_ok]
  decide +kernel
def t80956 : CertTree := (.branch false t119398 [(2,t119399),(4,t119400),(7,t119401)])
theorem t80956_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,9,0,3,5] [] [] t80956 = true := by
  dsimp only [t80956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119398_ok,t119399_ok,t119400_ok,t119401_ok]
  decide +kernel
def t80955 : CertTree := (.branch false t119394 [(2,t119395),(6,t119396),(7,t119397)])
theorem t80955_ok : checkTreeNode 11 72 10 [1,6,0,4,9,2,0,0,3,5] [] [] t80955 = true := by
  dsimp only [t80955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119394_ok,t119395_ok,t119396_ok,t119397_ok]
  decide +kernel
def t80954 : CertTree := (.branch false t119390 [(4,t119391),(6,t119392),(7,t119393)])
theorem t80954_ok : checkTreeNode 11 72 10 [1,6,9,4,0,2,0,0,3,5] [] [] t80954 = true := by
  dsimp only [t80954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119390_ok,t119391_ok,t119392_ok,t119393_ok]
  decide +kernel
def t80953 : CertTree := (.dual 20 [(2,p 0x55524e61e394834418820c2),(1,p 0x54f1ce61a314824318818c2)] [])
theorem t80953_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,0,3,5] [9] [] t80953 = true := by
  decide +kernel
def t80952 : CertTree := (.branch false t119386 [(1,t119387),(4,t119388),(6,t119389)])
theorem t80952_ok : checkTreeNode 11 72 10 [1,0,7,4,0,2,0,5,3,6] [] [] t80952 = true := by
  dsimp only [t80952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119386_ok,t119387_ok,t119388_ok,t119389_ok]
  decide +kernel
def t80951 : CertTree := (.branch false t119382 [(2,t119383),(4,t119384),(6,t119385)])
theorem t80951_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,5,3,9] [] [] t80951 = true := by
  dsimp only [t80951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119382_ok,t119383_ok,t119384_ok,t119385_ok]
  decide +kernel
def t80950 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t80950_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,9,5,3,0] [] [] t80950 = true := by
  decide +kernel
def t80949 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t80949_ok : checkTreeNode 11 72 10 [1,6,0,4,9,2,0,5,3,0] [] [] t80949 = true := by
  decide +kernel
def t80948 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t80948_ok : checkTreeNode 11 72 10 [1,6,9,4,0,2,0,5,3,0] [] [] t80948 = true := by
  decide +kernel
def t80947 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t80947_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,5,3,0] [9] [] t80947 = true := by
  decide +kernel
def t80946 : CertTree := (.branch false t119378 [(1,t119379),(4,t119380),(7,t119381)])
theorem t80946_ok : checkTreeNode 11 72 10 [1,0,8,4,0,2,5,0,3,6] [] [] t80946 = true := by
  dsimp only [t80946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119378_ok,t119379_ok,t119380_ok,t119381_ok]
  decide +kernel
def t80945 : CertTree := (.conflictDup 5 7 7 9)
theorem t80945_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,9,8,3,7] [] [] t80945 = true := by
  decide +kernel
def t80944 : CertTree := (.conflictDup 4 6 7 9)
theorem t80944_ok : checkTreeNode 11 72 10 [1,5,0,4,9,2,0,8,3,7] [] [] t80944 = true := by
  decide +kernel
def t80943 : CertTree := (.conflictDup 1 4 7 10)
theorem t80943_ok : checkTreeNode 11 72 10 [1,5,9,4,0,2,0,8,3,7] [] [] t80943 = true := by
  decide +kernel
def t80942 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80942_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,0,8,3,7] [9] [] t80942 = true := by
  decide +kernel
def t80941 : CertTree := (.conflictDup 5 7 8 10)
theorem t80941_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,9,7,3,8] [] [] t80941 = true := by
  decide +kernel
def t80940 : CertTree := (.conflictDup 4 6 8 10)
theorem t80940_ok : checkTreeNode 11 72 10 [1,5,0,4,9,2,0,7,3,8] [] [] t80940 = true := by
  decide +kernel
def t80939 : CertTree := (.conflictDup 1 4 7 10)
theorem t80939_ok : checkTreeNode 11 72 10 [1,5,9,4,0,2,0,7,3,8] [] [] t80939 = true := by
  decide +kernel
def t80938 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80938_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,0,7,3,8] [9] [] t80938 = true := by
  decide +kernel
def t80937 : CertTree := (.branch false t119374 [(2,t119375),(4,t119376),(7,t119377)])
theorem t80937_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,7,0,3,8] [] [] t80937 = true := by
  dsimp only [t80937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119374_ok,t119375_ok,t119376_ok,t119377_ok]
  decide +kernel
def t47284 : CertTree := (.advance 7 9 t80959)
theorem t47284_ok : checkTreeNode 11 72 9 [1,0,7,4,0,2,0,6,3,5] [] [] t47284 = true := by
  dsimp only [t47284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80959_ok]
  decide +kernel
def t47283 : CertTree := (.advance 5 7 t80958)
theorem t47283_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,7,0,3,5] [] [] t47283 = true := by
  dsimp only [t47283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80958_ok]
  decide +kernel
def t47282 : CertTree := (.branch false t80953 [(2,t80954),(4,t80955),(6,t80956),(7,t80957)])
theorem t47282_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,0,3,5] [] [] t47282 = true := by
  dsimp only [t47282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80953_ok,t80954_ok,t80955_ok,t80956_ok,t80957_ok]
  decide +kernel
def t47281 : CertTree := (.advance 8 10 t80952)
theorem t47281_ok : checkTreeNode 11 72 9 [1,0,7,4,0,2,0,5,3,6] [] [] t47281 = true := by
  dsimp only [t47281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80952_ok]
  decide +kernel
def t47280 : CertTree := (.branch false t80947 [(2,t80948),(4,t80949),(6,t80950),(9,t80951)])
theorem t47280_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,5,3,0] [] [] t47280 = true := by
  dsimp only [t47280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80947_ok,t80948_ok,t80949_ok,t80950_ok,t80951_ok]
  decide +kernel
def t47279 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t47279_ok : checkTreeNode 11 72 9 [1,0,0,4,0,2,5,8,3,6] [] [] t47279 = true := by
  decide +kernel
def t47278 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t47278_ok : checkTreeNode 11 72 9 [1,0,0,4,8,2,5,0,3,6] [] [] t47278 = true := by
  decide +kernel
def t47277 : CertTree := (.advance 8 10 t80946)
theorem t47277_ok : checkTreeNode 11 72 9 [1,0,8,4,0,2,5,0,3,6] [] [] t47277 = true := by
  dsimp only [t47277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80946_ok]
  decide +kernel
def t47276 : CertTree := (.conflictDup 0 2 8 10)
theorem t47276_ok : checkTreeNode 11 72 9 [1,8,0,4,0,2,5,0,3,6] [] [] t47276 = true := by
  decide +kernel
def t47275 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t47275_ok : checkTreeNode 11 72 9 [1,0,0,4,0,2,5,0,3,6] [8] [] t47275 = true := by
  decide +kernel
def t47274 : CertTree := (.branch false t80942 [(2,t80943),(4,t80944),(6,t80945)])
theorem t47274_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,8,3,7] [] [] t47274 = true := by
  dsimp only [t47274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80942_ok,t80943_ok,t80944_ok,t80945_ok]
  decide +kernel
def t47273 : CertTree := (.conflictDup 5 7 8 10)
theorem t47273_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,8,0,3,7] [] [] t47273 = true := by
  decide +kernel
def t47272 : CertTree := (.conflictDup 4 6 8 10)
theorem t47272_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,0,0,3,7] [] [] t47272 = true := by
  decide +kernel
def t47271 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t47271_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,0,0,3,7] [] [] t47271 = true := by
  decide +kernel
def t47270 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47270_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,0,3,7] [8] [] t47270 = true := by
  decide +kernel
def t47269 : CertTree := (.branch false t80938 [(2,t80939),(4,t80940),(6,t80941)])
theorem t47269_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,7,3,8] [] [] t47269 = true := by
  dsimp only [t47269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80938_ok,t80939_ok,t80940_ok,t80941_ok]
  decide +kernel
def t47268 : CertTree := (.conflictDup 5 7 7 9)
theorem t47268_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,8,7,3,0] [] [] t47268 = true := by
  decide +kernel
def t47267 : CertTree := (.conflictDup 4 6 7 9)
theorem t47267_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,0,7,3,0] [] [] t47267 = true := by
  decide +kernel
def t47266 : CertTree := (.dual 9999 [(833,p 0x15294914a41324e61a2948),(2500,p 0x15294914a40f1ce61a2948)] [])
theorem t47266_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,0,7,3,0] [] [] t47266 = true := by
  decide +kernel
def t47265 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t47265_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,7,3,0] [8] [] t47265 = true := by
  decide +kernel
def t47264 : CertTree := (.advance 5 7 t80937)
theorem t47264_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,7,0,3,8] [] [] t47264 = true := by
  dsimp only [t47264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80937_ok]
  decide +kernel
def t47263 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t47263_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,7,8,3,0] [] [] t47263 = true := by
  decide +kernel
def t47262 : CertTree := (.dual 10005 [(556,p 0xa94a495290714830a41442083c718838c2),(555,p 0x2a52924c941c420c1c318818c2)] [])
theorem t47262_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,7,0,3,0] [] [] t47262 = true := by
  decide +kernel
def t47261 : CertTree := (.dual 10003 [(417,p 0xa94a49529071483111ca40e51862883142),(833,p 0x1529492a4a0e25061e3148),(5417,p 0x5294)] [])
theorem t47261_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,7,0,3,0] [] [] t47261 = true := by
  decide +kernel
def t47260 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47260_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,7,0,3,0] [8] [] t47260 = true := by
  decide +kernel
def t23710 : CertTree := (.conflictDup 5 7 7 9)
theorem t23710_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,7,6,3,5] [] [] t23710 = true := by
  decide +kernel
def t23709 : CertTree := (.conflictDup 4 6 7 9)
theorem t23709_ok : checkTreeNode 11 72 8 [1,0,0,4,7,2,0,6,3,5] [] [] t23709 = true := by
  decide +kernel
def t23708 : CertTree := (.advance 8 10 t47284)
theorem t23708_ok : checkTreeNode 11 72 8 [1,0,7,4,0,2,0,6,3,5] [] [] t23708 = true := by
  dsimp only [t23708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47284_ok]
  decide +kernel
def t23707 : CertTree := (.conflictDup 0 2 8 10)
theorem t23707_ok : checkTreeNode 11 72 8 [1,7,0,4,0,2,0,6,3,5] [] [] t23707 = true := by
  decide +kernel
def t23706 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23706_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,0,6,3,5] [7] [] t23706 = true := by
  decide +kernel
def t23705 : CertTree := (.conflictDup 2 4 7 9)
theorem t23705_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,0,7,3,5] [] [] t23705 = true := by
  decide +kernel
def t23704 : CertTree := (.advance 8 10 t47283)
theorem t23704_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,7,0,3,5] [] [] t23704 = true := by
  dsimp only [t23704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47283_ok]
  decide +kernel
def t23703 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t23703_ok : checkTreeNode 11 72 8 [1,0,6,4,7,2,0,0,3,5] [] [] t23703 = true := by
  decide +kernel
def t23702 : CertTree := (.conflictDup 0 2 8 10)
theorem t23702_ok : checkTreeNode 11 72 8 [1,7,6,4,0,2,0,0,3,5] [] [] t23702 = true := by
  decide +kernel
def t23701 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23701_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,0,0,3,5] [7] [] t23701 = true := by
  decide +kernel
def t23700 : CertTree := (.advance 8 10 t47282)
theorem t23700_ok : checkTreeNode 11 72 8 [1,6,0,4,0,2,0,0,3,5] [] [] t23700 = true := by
  dsimp only [t23700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47282_ok]
  decide +kernel
def t23699 : CertTree := (.conflictDup 5 7 8 10)
theorem t23699_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,7,5,3,6] [] [] t23699 = true := by
  decide +kernel
def t23698 : CertTree := (.conflictDup 4 6 8 10)
theorem t23698_ok : checkTreeNode 11 72 8 [1,0,0,4,7,2,0,5,3,6] [] [] t23698 = true := by
  decide +kernel
def t23697 : CertTree := (.advance 7 9 t47281)
theorem t23697_ok : checkTreeNode 11 72 8 [1,0,7,4,0,2,0,5,3,6] [] [] t23697 = true := by
  dsimp only [t23697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47281_ok]
  decide +kernel
def t23696 : CertTree := (.conflictDup 0 2 7 9)
theorem t23696_ok : checkTreeNode 11 72 8 [1,7,0,4,0,2,0,5,3,6] [] [] t23696 = true := by
  decide +kernel
def t23695 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23695_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,0,5,3,6] [7] [] t23695 = true := by
  decide +kernel
def t23694 : CertTree := (.advance 7 9 t47280)
theorem t23694_ok : checkTreeNode 11 72 8 [1,6,0,4,0,2,0,5,3,0] [] [] t23694 = true := by
  dsimp only [t23694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47280_ok]
  decide +kernel
def t23693 : CertTree := (.branch false t47275 [(1,t47276),(2,t47277),(4,t47278),(7,t47279)])
theorem t23693_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,5,0,3,6] [] [] t23693 = true := by
  dsimp only [t23693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47275_ok,t47276_ok,t47277_ok,t47278_ok,t47279_ok]
  decide +kernel
def t23692 : CertTree := (.branch false t47270 [(2,t47271),(4,t47272),(6,t47273),(7,t47274)])
theorem t23692_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,0,3,7] [] [] t23692 = true := by
  dsimp only [t23692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47270_ok,t47271_ok,t47272_ok,t47273_ok,t47274_ok]
  decide +kernel
def t23691 : CertTree := (.branch false t47265 [(2,t47266),(4,t47267),(6,t47268),(9,t47269)])
theorem t23691_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,7,3,0] [] [] t23691 = true := by
  dsimp only [t23691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47265_ok,t47266_ok,t47267_ok,t47268_ok,t47269_ok]
  decide +kernel
def t23690 : CertTree := (.branch false t47260 [(2,t47261),(4,t47262),(7,t47263),(9,t47264)])
theorem t23690_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,7,0,3,0] [] [] t23690 = true := by
  dsimp only [t23690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47260_ok,t47261_ok,t47262_ok,t47263_ok,t47264_ok]
  decide +kernel
def t23689 : CertTree := (.dual 16 [(1,p 0x1529492a992730839439c834618830c2),(3,p 0xa94a4933c739818c6),(1,p 0x2a52924c739c18c6)] [])
theorem t23689_ok : checkTreeNode 11 72 8 [1,5,0,4,7,2,0,0,3,0] [] [] t23689 = true := by
  decide +kernel
def t23688 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t23688_ok : checkTreeNode 11 72 8 [1,5,7,4,0,2,0,0,3,0] [] [] t23688 = true := by
  decide +kernel
def t23687 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t23687_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,0,3,0] [7] [] t23687 = true := by
  decide +kernel
def t9304 : CertTree := (.branch false t23706 [(1,t23707),(2,t23708),(4,t23709),(6,t23710)])
theorem t9304_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,6,3,5] [] [] t9304 = true := by
  dsimp only [t9304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23706_ok,t23707_ok,t23708_ok,t23709_ok,t23710_ok]
  decide +kernel
def t9303 : CertTree := (.conflictDup 5 7 8 10)
theorem t9303_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,6,0,3,5] [] [] t9303 = true := by
  decide +kernel
def t9302 : CertTree := (.conflictDup 4 6 8 10)
theorem t9302_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,0,0,3,5] [] [] t9302 = true := by
  decide +kernel
def t9301 : CertTree := (.branch false t23701 [(1,t23702),(4,t23703),(6,t23704),(7,t23705)])
theorem t9301_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,0,0,3,5] [] [] t9301 = true := by
  dsimp only [t9301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23701_ok,t23702_ok,t23703_ok,t23704_ok,t23705_ok]
  decide +kernel
def t9300 : CertTree := (.advance 0 2 t23700)
theorem t9300_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,0,0,3,5] [] [] t9300 = true := by
  dsimp only [t9300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23700_ok]
  decide +kernel
def t9299 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t9299_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,0,3,5] [6] [] t9299 = true := by
  decide +kernel
def t9298 : CertTree := (.branch false t23695 [(1,t23696),(2,t23697),(4,t23698),(6,t23699)])
theorem t9298_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,5,3,6] [] [] t9298 = true := by
  dsimp only [t9298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23695_ok,t23696_ok,t23697_ok,t23698_ok,t23699_ok]
  decide +kernel
def t9297 : CertTree := (.conflictDup 5 7 7 9)
theorem t9297_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,6,5,3,0] [] [] t9297 = true := by
  decide +kernel
def t9296 : CertTree := (.conflictDup 4 6 7 9)
theorem t9296_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,0,5,3,0] [] [] t9296 = true := by
  decide +kernel
def t9295 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t9295_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,0,5,3,0] [] [] t9295 = true := by
  decide +kernel
def t9294 : CertTree := (.advance 0 2 t23694)
theorem t9294_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,0,5,3,0] [] [] t9294 = true := by
  dsimp only [t9294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23694_ok]
  decide +kernel
def t9293 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9293_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,5,3,0] [6] [] t9293 = true := by
  decide +kernel
def t9292 : CertTree := (.advance 5 7 t23693)
theorem t9292_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,5,0,3,6] [] [] t9292 = true := by
  dsimp only [t9292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23693_ok]
  decide +kernel
def t9291 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9291_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,5,6,3,0] [] [] t9291 = true := by
  decide +kernel
def t9290 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t9290_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,5,0,3,0] [] [] t9290 = true := by
  decide +kernel
def t9289 : CertTree := (.dual 10008 [(152,p 0x1529492a520e29062641481ca31e3882),(909,p 0x1529492a520e29061e394818a3122082),(1363,p 0x294a0a1082)] [])
theorem t9289_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,5,0,3,0] [] [] t9289 = true := by
  decide +kernel
def t9288 : CertTree := (.conflictDup 0 2 5 7)
theorem t9288_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,5,0,3,0] [] [] t9288 = true := by
  decide +kernel
def t9287 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9287_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,5,0,3,0] [6] [] t9287 = true := by
  decide +kernel
def t9286 : CertTree := (.conflictDup 2 4 8 10)
theorem t9286_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,0,0,3,6] [] [] t9286 = true := by
  decide +kernel
def t9285 : CertTree := (.conflictDup 2 4 7 9)
theorem t9285_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,0,6,3,0] [] [] t9285 = true := by
  decide +kernel
def t9284 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t9284_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,6,0,3,0] [] [] t9284 = true := by
  decide +kernel
def t9283 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t9283_ok : checkTreeNode 11 72 7 [1,0,5,4,6,2,0,0,3,0] [] [] t9283 = true := by
  decide +kernel
def t9282 : CertTree := (.dual 8 [(1,p 0x2a52924cf1ce61a2948),(2,p 0xa94a4933c7398314a),(1,p 0xa94a4933c7398294a)] [])
theorem t9282_ok : checkTreeNode 11 72 7 [1,6,5,4,0,2,0,0,3,0] [] [] t9282 = true := by
  decide +kernel
def t9281 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9281_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,0,0,3,0] [6] [] t9281 = true := by
  decide +kernel
def t9280 : CertTree := (.branch false t23687 [(2,t23688),(4,t23689),(6,t23690),(7,t23691),(9,t23692)])
theorem t9280_ok : checkTreeNode 11 72 7 [1,5,0,4,0,2,0,0,3,0] [] [] t9280 = true := by
  dsimp only [t9280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23687_ok,t23688_ok,t23689_ok,t23690_ok,t23691_ok,t23692_ok]
  decide +kernel
def t2827 : CertTree := (.branch false t9299 [(1,t9300),(2,t9301),(4,t9302),(6,t9303),(7,t9304)])
theorem t2827_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,0,3,5] [] [] t2827 = true := by
  dsimp only [t2827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9299_ok,t9300_ok,t9301_ok,t9302_ok,t9303_ok,t9304_ok]
  decide +kernel
def t2826 : CertTree := (.branch false t9293 [(1,t9294),(2,t9295),(4,t9296),(6,t9297),(9,t9298)])
theorem t2826_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,5,3,0] [] [] t2826 = true := by
  dsimp only [t2826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9293_ok,t9294_ok,t9295_ok,t9296_ok,t9297_ok,t9298_ok]
  decide +kernel
def t2825 : CertTree := (.branch false t9287 [(1,t9288),(2,t9289),(4,t9290),(7,t9291),(9,t9292)])
theorem t2825_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,5,0,3,0] [] [] t2825 = true := by
  dsimp only [t2825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9287_ok,t9288_ok,t9289_ok,t9290_ok,t9291_ok,t9292_ok]
  decide +kernel
def t2824 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t2824_ok : checkTreeNode 11 72 6 [1,0,0,4,5,2,0,0,3,0] [] [] t2824 = true := by
  decide +kernel
def t2823 : CertTree := (.branch false t9281 [(1,t9282),(4,t9283),(6,t9284),(7,t9285),(9,t9286)])
theorem t2823_ok : checkTreeNode 11 72 6 [1,0,5,4,0,2,0,0,3,0] [] [] t2823 = true := by
  dsimp only [t2823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9281_ok,t9282_ok,t9283_ok,t9284_ok,t9285_ok,t9286_ok]
  decide +kernel
def t2822 : CertTree := (.advance 0 2 t9280)
theorem t2822_ok : checkTreeNode 11 72 6 [1,5,0,4,0,2,0,0,3,0] [] [] t2822 = true := by
  dsimp only [t2822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9280_ok]
  decide +kernel
def t2821 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t2821_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,0,3,0] [5] [] t2821 = true := by
  decide +kernel
def t606 : CertTree := (.branch false t2821 [(1,t2822),(2,t2823),(4,t2824),(6,t2825),(7,t2826),(9,t2827)])
theorem t606_ok : checkTreeNode 11 72 5 [1,0,0,4,0,2,0,0,3,0] [] [] t606 = true := by
  dsimp only [t606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2821_ok,t2822_ok,t2823_ok,t2824_ok,t2825_ok,t2826_ok,t2827_ok]
  decide +kernel
end Pure11L72
