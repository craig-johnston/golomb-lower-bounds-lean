import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211734 : CertTree := (.conflictDup 2 4 5 7)
theorem t211734_ok : checkTreeNode 11 72 14 [1,0,8,11,4,6,13,3,2,7] [] [] t211734 = true := by
  decide +kernel
def t211733 : CertTree := (.conflictDup 1 3 3 6)
theorem t211733_ok : checkTreeNode 11 72 14 [1,13,8,11,4,6,0,3,2,7] [] [] t211733 = true := by
  decide +kernel
def t211732 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211732_ok : checkTreeNode 11 72 14 [1,0,8,11,4,6,0,3,2,7] [13] [] t211732 = true := by
  decide +kernel
def t191170 : CertTree := (.conflictDup 3 6 6 10)
theorem t191170_ok : checkTreeNode 11 72 13 [1,0,7,10,4,9,12,3,2,6] [] [] t191170 = true := by
  decide +kernel
def t191169 : CertTree := (.conflictDup 0 2 4 6)
theorem t191169_ok : checkTreeNode 11 72 13 [1,12,7,10,4,9,0,3,2,6] [] [] t191169 = true := by
  decide +kernel
def t191168 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191168_ok : checkTreeNode 11 72 13 [1,0,7,10,4,9,0,3,2,6] [12] [] t191168 = true := by
  decide +kernel
def t191167 : CertTree := (.conflictDup 3 6 6 10)
theorem t191167_ok : checkTreeNode 11 72 13 [1,0,7,9,4,10,12,3,2,6] [] [] t191167 = true := by
  decide +kernel
def t191166 : CertTree := (.conflictDup 0 2 3 5)
theorem t191166_ok : checkTreeNode 11 72 13 [1,12,7,9,4,10,0,3,2,6] [] [] t191166 = true := by
  decide +kernel
def t191165 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191165_ok : checkTreeNode 11 72 13 [1,0,7,9,4,10,0,3,2,6] [12] [] t191165 = true := by
  decide +kernel
def t191164 : CertTree := (.branch false t211732 [(1,t211733),(6,t211734)])
theorem t191164_ok : checkTreeNode 11 72 13 [1,0,8,11,4,6,0,3,2,7] [] [] t191164 = true := by
  dsimp only [t191164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211732_ok,t211733_ok,t211734_ok]
  decide +kernel
def t161625 : CertTree := (.branch false t191168 [(1,t191169),(6,t191170)])
theorem t161625_ok : checkTreeNode 11 72 12 [1,0,7,10,4,9,0,3,2,6] [] [] t161625 = true := by
  dsimp only [t161625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191168_ok,t191169_ok,t191170_ok]
  decide +kernel
def t161624 : CertTree := (.branch false t191165 [(1,t191166),(6,t191167)])
theorem t161624_ok : checkTreeNode 11 72 12 [1,0,7,9,4,10,0,3,2,6] [] [] t161624 = true := by
  dsimp only [t161624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191165_ok,t191166_ok,t191167_ok]
  decide +kernel
def t161623 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t161623_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,11,3,2,7] [] [] t161623 = true := by
  decide +kernel
def t161622 : CertTree := (.advance 7 10 t191164)
theorem t161622_ok : checkTreeNode 11 72 12 [1,0,8,11,4,6,0,3,2,7] [] [] t161622 = true := by
  dsimp only [t161622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191164_ok]
  decide +kernel
def t161621 : CertTree := (.conflictDup 0 2 7 10)
theorem t161621_ok : checkTreeNode 11 72 12 [1,11,8,0,4,6,0,3,2,7] [] [] t161621 = true := by
  decide +kernel
def t161620 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t161620_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,0,3,2,7] [11] [] t161620 = true := by
  decide +kernel
def t125298 : CertTree := (.conflictDup 4 6 6 8)
theorem t125298_ok : checkTreeNode 11 72 11 [1,0,7,0,4,9,10,3,2,6] [] [] t125298 = true := by
  decide +kernel
def t125297 : CertTree := (.advance 7 10 t161625)
theorem t125297_ok : checkTreeNode 11 72 11 [1,0,7,10,4,9,0,3,2,6] [] [] t125297 = true := by
  dsimp only [t125297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161625_ok]
  decide +kernel
def t125296 : CertTree := (.conflictDup 0 2 7 10)
theorem t125296_ok : checkTreeNode 11 72 11 [1,10,7,0,4,9,0,3,2,6] [] [] t125296 = true := by
  decide +kernel
def t125295 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t125295_ok : checkTreeNode 11 72 11 [1,0,7,0,4,9,0,3,2,6] [10] [] t125295 = true := by
  decide +kernel
def t125294 : CertTree := (.conflictDup 3 5 6 8)
theorem t125294_ok : checkTreeNode 11 72 11 [1,0,7,9,4,0,10,3,2,6] [] [] t125294 = true := by
  decide +kernel
def t125293 : CertTree := (.advance 7 10 t161624)
theorem t125293_ok : checkTreeNode 11 72 11 [1,0,7,9,4,10,0,3,2,6] [] [] t125293 = true := by
  dsimp only [t125293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161624_ok]
  decide +kernel
def t125292 : CertTree := (.conflictDup 0 2 7 10)
theorem t125292_ok : checkTreeNode 11 72 11 [1,10,7,9,4,0,0,3,2,6] [] [] t125292 = true := by
  decide +kernel
def t125291 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t125291_ok : checkTreeNode 11 72 11 [1,0,7,9,4,0,0,3,2,6] [10] [] t125291 = true := by
  decide +kernel
def t125290 : CertTree := (.branch false t161620 [(1,t161621),(3,t161622),(6,t161623)])
theorem t125290_ok : checkTreeNode 11 72 11 [1,0,8,0,4,6,0,3,2,7] [] [] t125290 = true := by
  dsimp only [t125290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161620_ok,t161621_ok,t161622_ok,t161623_ok]
  decide +kernel
def t125289 : CertTree := (.conflictDup 4 6 8 10)
theorem t125289_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,3,2,10] [] [] t125289 = true := by
  decide +kernel
def t125288 : CertTree := (.conflictDup 3 5 6 8)
theorem t125288_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,10,3,2,0] [] [] t125288 = true := by
  decide +kernel
def t125287 : CertTree := (.dual 16 [(1,p 0x54a524529054939849ca),(2,p 0xa94a48a52049ce),(1,p 0x54a5245290),(3,p 0x5294)] [])
theorem t125287_ok : checkTreeNode 11 72 11 [1,6,10,9,4,8,0,3,2,0] [] [] t125287 = true := by
  decide +kernel
def t125286 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125286_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,3,2,0] [10] [] t125286 = true := by
  decide +kernel
def t125285 : CertTree := (.conflictDup 3 5 8 10)
theorem t125285_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,3,2,10] [] [] t125285 = true := by
  decide +kernel
def t125284 : CertTree := (.conflictDup 4 6 6 8)
theorem t125284_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,10,3,2,0] [] [] t125284 = true := by
  decide +kernel
def t125283 : CertTree := (.dual 4 [(1,p 0x2a529229482639cc)] [])
theorem t125283_ok : checkTreeNode 11 72 11 [1,6,10,8,4,9,0,3,2,0] [] [] t125283 = true := by
  decide +kernel
def t125282 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125282_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,3,2,0] [10] [] t125282 = true := by
  decide +kernel
def t86385 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t86385_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,9,3,2,6] [] [] t86385 = true := by
  decide +kernel
def t86384 : CertTree := (.branch false t125295 [(1,t125296),(3,t125297),(6,t125298)])
theorem t86384_ok : checkTreeNode 11 72 10 [1,0,7,0,4,9,0,3,2,6] [] [] t86384 = true := by
  dsimp only [t86384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125295_ok,t125296_ok,t125297_ok,t125298_ok]
  decide +kernel
def t86383 : CertTree := (.branch false t125291 [(1,t125292),(5,t125293),(6,t125294)])
theorem t86383_ok : checkTreeNode 11 72 10 [1,0,7,9,4,0,0,3,2,6] [] [] t86383 = true := by
  dsimp only [t86383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125291_ok,t125292_ok,t125293_ok,t125294_ok]
  decide +kernel
def t86382 : CertTree := (.dual 3 [(1,p 0x4cd18c5162106)] [])
theorem t86382_ok : checkTreeNode 11 72 10 [1,9,7,0,4,0,0,3,2,6] [] [] t86382 = true := by
  decide +kernel
def t86381 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t86381_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,0,3,2,6] [9] [] t86381 = true := by
  decide +kernel
def t86380 : CertTree := (.advance 4 6 t125290)
theorem t86380_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,0,3,2,7] [] [] t86380 = true := by
  dsimp only [t86380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125290_ok]
  decide +kernel
def t86379 : CertTree := (.dual 10 [(1,p 0x1524e612728d2c318818c2),(5,p 0x1218c6)] [])
theorem t86379_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,3,2,9] [] [] t86379 = true := by
  decide +kernel
def t86378 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t86378_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,9,3,2,0] [] [] t86378 = true := by
  decide +kernel
def t86377 : CertTree := (.dual 10000 [(833,p 0xa94a48a520a92730939439c834618830c2),(834,p 0x54a52439ce),(5000,p 0x5294)] [])
theorem t86377_ok : checkTreeNode 11 72 10 [1,7,0,9,4,6,0,3,2,0] [] [] t86377 = true := by
  decide +kernel
def t86376 : CertTree := (.dual 5001 [(349,p 0xa94a48a520a94730939478c41862083102),(116,p 0x2a529229482649cc1ce51a2106),(2907,p 0x5294)] [])
theorem t86376_ok : checkTreeNode 11 72 10 [1,7,9,0,4,6,0,3,2,0] [] [] t86376 = true := by
  decide +kernel
def t86375 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t86375_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,3,2,0] [9] [] t86375 = true := by
  decide +kernel
def t86374 : CertTree := (.dual 10001 [(1667,p 0x99a318a24318818c2),(833,p 0x1334631418c6),(2500,p 0xf34631418c6)] [])
theorem t86374_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,0,3,2,9] [] [] t86374 = true := by
  decide +kernel
def t86373 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831431882c518828c2),(1,p 0xa94a48a520528e4c831431882c418820c2)] [])
theorem t86373_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,9,3,2,0] [] [] t86373 = true := by
  decide +kernel
def t86372 : CertTree := (.dual 10000 [(833,p 0xa94a48a520a92730939439c834618830c2),(834,p 0x54a52439ce),(5000,p 0x5294)] [])
theorem t86372_ok : checkTreeNode 11 72 10 [1,7,0,6,4,9,0,3,2,0] [] [] t86372 = true := by
  decide +kernel
def t86371 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t86371_ok : checkTreeNode 11 72 10 [1,7,9,6,4,0,0,3,2,0] [] [] t86371 = true := by
  decide +kernel
def t86370 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t86370_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,0,3,2,0] [9] [] t86370 = true := by
  decide +kernel
def t86369 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t86369_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,9,3,2,8] [] [] t86369 = true := by
  decide +kernel
def t86368 : CertTree := (.conflictDup 3 5 7 10)
theorem t86368_ok : checkTreeNode 11 72 10 [1,0,6,9,4,7,0,3,2,8] [] [] t86368 = true := by
  decide +kernel
def t86367 : CertTree := (.conflictDup 0 2 8 10)
theorem t86367_ok : checkTreeNode 11 72 10 [1,9,6,0,4,7,0,3,2,8] [] [] t86367 = true := by
  decide +kernel
def t86366 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86366_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,0,3,2,8] [9] [] t86366 = true := by
  decide +kernel
def t86365 : CertTree := (.dual 4 [(1,p 0x12738b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t86365_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,3,2,9] [] [] t86365 = true := by
  decide +kernel
def t86364 : CertTree := (.conflictDup 4 6 6 8)
theorem t86364_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,9,3,2,0] [] [] t86364 = true := by
  decide +kernel
def t86363 : CertTree := (.branch false t125286 [(2,t125287),(6,t125288),(9,t125289)])
theorem t86363_ok : checkTreeNode 11 72 10 [1,6,0,9,4,8,0,3,2,0] [] [] t86363 = true := by
  dsimp only [t86363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125286_ok,t125287_ok,t125288_ok,t125289_ok]
  decide +kernel
def t86362 : CertTree := (.dual 5000 [(263,p 0xa94a48a520a92730839468a41852082902),(1316,p 0x15294914a40839c2908)] [])
theorem t86362_ok : checkTreeNode 11 72 10 [1,6,9,0,4,8,0,3,2,0] [] [] t86362 = true := by
  decide +kernel
def t86361 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t86361_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,3,2,0] [9] [] t86361 = true := by
  decide +kernel
def t86360 : CertTree := (.dual 10001 [(1667,p 0x99a318a24318818c2),(833,p 0x1334631418c6),(2500,p 0xf34631418c6)] [])
theorem t86360_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,3,2,9] [] [] t86360 = true := by
  decide +kernel
def t86359 : CertTree := (.conflictDup 3 5 6 8)
theorem t86359_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,9,3,2,0] [] [] t86359 = true := by
  decide +kernel
def t86358 : CertTree := (.branch false t125282 [(2,t125283),(6,t125284),(9,t125285)])
theorem t86358_ok : checkTreeNode 11 72 10 [1,6,0,8,4,9,0,3,2,0] [] [] t86358 = true := by
  dsimp only [t86358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125282_ok,t125283_ok,t125284_ok,t125285_ok]
  decide +kernel
def t86357 : CertTree := (.dual 10001 [(833,p 0x2a529229482a98c62863103186),(834,p 0x15294914a4134463143188)] [])
theorem t86357_ok : checkTreeNode 11 72 10 [1,6,9,8,4,0,0,3,2,0] [] [] t86357 = true := by
  decide +kernel
def t86356 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t86356_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,3,2,0] [9] [] t86356 = true := by
  decide +kernel
def t51892 : CertTree := (.branch false t86381 [(1,t86382),(3,t86383),(5,t86384),(6,t86385)])
theorem t51892_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,0,3,2,6] [] [] t51892 = true := by
  dsimp only [t51892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86381_ok,t86382_ok,t86383_ok,t86384_ok,t86385_ok]
  decide +kernel
def t51891 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t51891_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,8,3,2,7] [] [] t51891 = true := by
  decide +kernel
def t51890 : CertTree := (.conflictDup 3 5 7 10)
theorem t51890_ok : checkTreeNode 11 72 9 [1,0,0,8,4,6,0,3,2,7] [] [] t51890 = true := by
  decide +kernel
def t51889 : CertTree := (.advance 8 10 t86380)
theorem t51889_ok : checkTreeNode 11 72 9 [1,0,8,0,4,6,0,3,2,7] [] [] t51889 = true := by
  dsimp only [t51889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86380_ok]
  decide +kernel
def t51888 : CertTree := (.conflictDup 0 2 8 10)
theorem t51888_ok : checkTreeNode 11 72 9 [1,8,0,0,4,6,0,3,2,7] [] [] t51888 = true := by
  decide +kernel
def t51887 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t51887_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,0,3,2,7] [8] [] t51887 = true := by
  decide +kernel
def t51886 : CertTree := (.conflictDup 4 6 8 10)
theorem t51886_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,3,2,8] [] [] t51886 = true := by
  decide +kernel
def t51885 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t51885_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,8,3,2,0] [] [] t51885 = true := by
  decide +kernel
def t51884 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t51884_ok : checkTreeNode 11 72 9 [1,0,7,8,4,6,0,3,2,0] [] [] t51884 = true := by
  decide +kernel
def t51883 : CertTree := (.dual 8 [(1,p 0xa94a48a520992730839468c41842082102),(5,p 0x5294)] [])
theorem t51883_ok : checkTreeNode 11 72 9 [1,8,7,0,4,6,0,3,2,0] [] [] t51883 = true := by
  decide +kernel
def t51882 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51882_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,3,2,0] [8] [] t51882 = true := by
  decide +kernel
def t51881 : CertTree := (.branch false t86375 [(2,t86376),(3,t86377),(6,t86378),(9,t86379)])
theorem t51881_ok : checkTreeNode 11 72 9 [1,7,0,0,4,6,0,3,2,0] [] [] t51881 = true := by
  dsimp only [t51881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86375_ok,t86376_ok,t86377_ok,t86378_ok,t86379_ok]
  decide +kernel
def t51880 : CertTree := (.branch false t86370 [(2,t86371),(5,t86372),(6,t86373),(9,t86374)])
theorem t51880_ok : checkTreeNode 11 72 9 [1,7,0,6,4,0,0,3,2,0] [] [] t51880 = true := by
  dsimp only [t51880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86370_ok,t86371_ok,t86372_ok,t86373_ok,t86374_ok]
  decide +kernel
def t51879 : CertTree := (.dual 10000 [(294,p 0x990628d14830e1882),(1177,p 0x78c628b10830e1882),(882,p 0x68c628b10830a1082),(1176,p 0x1a318a14840a1082)] [])
theorem t51879_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,8,3,2,7] [] [] t51879 = true := by
  decide +kernel
def t51878 : CertTree := (.conflictDup 4 6 7 10)
theorem t51878_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,0,3,2,7] [] [] t51878 = true := by
  decide +kernel
def t51877 : CertTree := (.conflictDup 3 5 7 10)
theorem t51877_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,0,3,2,7] [] [] t51877 = true := by
  decide +kernel
def t51876 : CertTree := (.conflictDup 0 2 8 10)
theorem t51876_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,0,3,2,7] [] [] t51876 = true := by
  decide +kernel
def t51875 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t51875_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,0,3,2,7] [8] [] t51875 = true := by
  decide +kernel
def t51874 : CertTree := (.branch false t86366 [(1,t86367),(3,t86368),(6,t86369)])
theorem t51874_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,3,2,8] [] [] t51874 = true := by
  dsimp only [t51874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86366_ok,t86367_ok,t86368_ok,t86369_ok]
  decide +kernel
def t51873 : CertTree := (.conflictDup 4 6 6 8)
theorem t51873_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,8,3,2,0] [] [] t51873 = true := by
  decide +kernel
def t51872 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t51872_ok : checkTreeNode 11 72 9 [1,0,6,8,4,7,0,3,2,0] [] [] t51872 = true := by
  decide +kernel
def t51871 : CertTree := (.dual 9999 [(357,p 0xa94a48a520a92730939468a41852082902),(1072,p 0x54a524529024e7162106),(714,p 0x15294914a40939c2908),(1071,p 0x15294914a40739c2908)] [])
theorem t51871_ok : checkTreeNode 11 72 9 [1,8,6,0,4,7,0,3,2,0] [] [] t51871 = true := by
  decide +kernel
def t51870 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51870_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,3,2,0] [8] [] t51870 = true := by
  decide +kernel
def t51869 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t51869_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,3,2,8] [] [] t51869 = true := by
  decide +kernel
def t51868 : CertTree := (.dual 3 [(1,p 0xa94a48a52078c628b1c318818c2)] [])
theorem t51868_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,8,3,2,0] [] [] t51868 = true := by
  decide +kernel
def t51867 : CertTree := (.branch false t86361 [(2,t86362),(3,t86363),(6,t86364),(9,t86365)])
theorem t51867_ok : checkTreeNode 11 72 9 [1,6,0,0,4,8,0,3,2,0] [] [] t51867 = true := by
  dsimp only [t51867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86361_ok,t86362_ok,t86363_ok,t86364_ok,t86365_ok]
  decide +kernel
def t51866 : CertTree := (.branch false t86356 [(2,t86357),(5,t86358),(6,t86359),(9,t86360)])
theorem t51866_ok : checkTreeNode 11 72 9 [1,6,0,8,4,0,0,3,2,0] [] [] t51866 = true := by
  dsimp only [t51866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86356_ok,t86357_ok,t86358_ok,t86359_ok,t86360_ok]
  decide +kernel
def t51865 : CertTree := (.dual 9999 [(357,p 0x15294914a4154c931468a41852082902),(1072,p 0x54a52452904cd18c5162106),(714,p 0x15294914a4133463142908),(1071,p 0x15294914a40f3463142908)] [])
theorem t51865_ok : checkTreeNode 11 72 9 [1,6,8,0,4,0,0,3,2,0] [] [] t51865 = true := by
  decide +kernel
def t51864 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t51864_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,3,2,0] [8] [] t51864 = true := by
  decide +kernel
def t26647 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t26647_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,7,3,2,6] [] [] t26647 = true := by
  decide +kernel
def t26646 : CertTree := (.conflictDup 4 6 7 10)
theorem t26646_ok : checkTreeNode 11 72 8 [1,0,0,0,4,7,0,3,2,6] [] [] t26646 = true := by
  decide +kernel
def t26645 : CertTree := (.conflictDup 3 5 7 10)
theorem t26645_ok : checkTreeNode 11 72 8 [1,0,0,7,4,0,0,3,2,6] [] [] t26645 = true := by
  decide +kernel
def t26644 : CertTree := (.advance 8 10 t51892)
theorem t26644_ok : checkTreeNode 11 72 8 [1,0,7,0,4,0,0,3,2,6] [] [] t26644 = true := by
  dsimp only [t26644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51892_ok]
  decide +kernel
def t26643 : CertTree := (.conflictDup 0 2 8 10)
theorem t26643_ok : checkTreeNode 11 72 8 [1,7,0,0,4,0,0,3,2,6] [] [] t26643 = true := by
  decide +kernel
def t26642 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t26642_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,0,3,2,6] [7] [] t26642 = true := by
  decide +kernel
def t26641 : CertTree := (.branch false t51887 [(1,t51888),(2,t51889),(3,t51890),(6,t51891)])
theorem t26641_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,3,2,7] [] [] t26641 = true := by
  dsimp only [t26641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51887_ok,t51888_ok,t51889_ok,t51890_ok,t51891_ok]
  decide +kernel
def t26640 : CertTree := (.conflictDup 4 6 6 8)
theorem t26640_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,7,3,2,0] [] [] t26640 = true := by
  decide +kernel
def t26639 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26639_ok : checkTreeNode 11 72 8 [1,0,0,7,4,6,0,3,2,0] [] [] t26639 = true := by
  decide +kernel
def t26638 : CertTree := (.branch false t51882 [(1,t51883),(3,t51884),(6,t51885),(9,t51886)])
theorem t26638_ok : checkTreeNode 11 72 8 [1,0,7,0,4,6,0,3,2,0] [] [] t26638 = true := by
  dsimp only [t26638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51882_ok,t51883_ok,t51884_ok,t51885_ok,t51886_ok]
  decide +kernel
def t26637 : CertTree := (.advance 0 2 t51881)
theorem t26637_ok : checkTreeNode 11 72 8 [1,7,0,0,4,6,0,3,2,0] [] [] t26637 = true := by
  dsimp only [t26637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51881_ok]
  decide +kernel
def t26636 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t26636_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,3,2,0] [7] [] t26636 = true := by
  decide +kernel
def t26635 : CertTree := (.dual 10000 [(3333,p 0x1334631448a1082),(1667,p 0x34631448a1082)] [])
theorem t26635_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,3,2,7] [] [] t26635 = true := by
  decide +kernel
def t26634 : CertTree := (.conflictDup 3 5 6 8)
theorem t26634_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,7,3,2,0] [] [] t26634 = true := by
  decide +kernel
def t26633 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26633_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,0,3,2,0] [] [] t26633 = true := by
  decide +kernel
def t26632 : CertTree := (.dual 16 [(1,p 0x15294914a4154c9314318818c3162882),(2,p 0x54a52452904cd18c50e1082),(1,p 0x15294914a40d18c50a1082),(3,p 0x5294)] [])
theorem t26632_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,0,3,2,0] [] [] t26632 = true := by
  decide +kernel
def t26631 : CertTree := (.advance 0 2 t51880)
theorem t26631_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,0,3,2,0] [] [] t26631 = true := by
  dsimp only [t26631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51880_ok]
  decide +kernel
def t26630 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t26630_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,3,2,0] [7] [] t26630 = true := by
  decide +kernel
def t26629 : CertTree := (.branch false t51875 [(1,t51876),(3,t51877),(5,t51878),(6,t51879)])
theorem t26629_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,3,2,7] [] [] t26629 = true := by
  dsimp only [t26629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51875_ok,t51876_ok,t51877_ok,t51878_ok,t51879_ok]
  decide +kernel
def t26628 : CertTree := (.dual 20 [(2,p 0x15294914a40a51c990628b14830e1882),(3,p 0x15294914a40a51c68c628b14830e1882)] [])
theorem t26628_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,7,3,2,0] [] [] t26628 = true := by
  decide +kernel
def t26627 : CertTree := (.branch false t51870 [(1,t51871),(3,t51872),(6,t51873),(9,t51874)])
theorem t26627_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,0,3,2,0] [] [] t26627 = true := by
  dsimp only [t26627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51870_ok,t51871_ok,t51872_ok,t51873_ok,t51874_ok]
  decide +kernel
def t26626 : CertTree := (.dual 16 [(1,p 0x15294914a4154c9314318818c3162882),(2,p 0x54a52452904cd18c50e1082),(1,p 0x15294914a40d18c50a1082),(3,p 0x5294)] [])
theorem t26626_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,0,3,2,0] [] [] t26626 = true := by
  decide +kernel
def t26625 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t26625_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,0,3,2,0] [] [] t26625 = true := by
  decide +kernel
def t26624 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t26624_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,3,2,0] [7] [] t26624 = true := by
  decide +kernel
def t26623 : CertTree := (.branch false t51864 [(2,t51865),(3,t51866),(5,t51867),(6,t51868),(9,t51869)])
theorem t26623_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,0,3,2,0] [] [] t26623 = true := by
  dsimp only [t26623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51864_ok,t51865_ok,t51866_ok,t51867_ok,t51868_ok,t51869_ok]
  decide +kernel
def t11006 : CertTree := (.branch false t26642 [(1,t26643),(2,t26644),(3,t26645),(5,t26646),(6,t26647)])
theorem t11006_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,3,2,6] [] [] t11006 = true := by
  dsimp only [t11006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26642_ok,t26643_ok,t26644_ok,t26645_ok,t26646_ok,t26647_ok]
  decide +kernel
def t11005 : CertTree := (.dual 16 [(1,p 0x2a5292294814a39324c51a6962882),(2,p 0x15294914a40d18c51638e1082),(1,p 0x15294914a40d18c51638a1082),(1,p 0xa52818c6),(2,p 0x5294)] [])
theorem t11005_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,6,3,2,0] [] [] t11005 = true := by
  decide +kernel
def t11004 : CertTree := (.branch false t26636 [(1,t26637),(2,t26638),(3,t26639),(6,t26640),(9,t26641)])
theorem t11004_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,0,3,2,0] [] [] t11004 = true := by
  dsimp only [t11004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26636_ok,t26637_ok,t26638_ok,t26639_ok,t26640_ok,t26641_ok]
  decide +kernel
def t11003 : CertTree := (.branch false t26630 [(1,t26631),(2,t26632),(5,t26633),(6,t26634),(9,t26635)])
theorem t11003_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,0,3,2,0] [] [] t11003 = true := by
  dsimp only [t11003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26630_ok,t26631_ok,t26632_ok,t26633_ok,t26634_ok,t26635_ok]
  decide +kernel
def t11002 : CertTree := (.branch false t26624 [(1,t26625),(3,t26626),(5,t26627),(6,t26628),(9,t26629)])
theorem t11002_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,0,3,2,0] [] [] t11002 = true := by
  dsimp only [t11002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26624_ok,t26625_ok,t26626_ok,t26627_ok,t26628_ok,t26629_ok]
  decide +kernel
def t11001 : CertTree := (.advance 0 2 t26623)
theorem t11001_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,0,3,2,0] [] [] t11001 = true := by
  dsimp only [t11001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26623_ok]
  decide +kernel
def t11000 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t11000_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,3,2,0] [6] [] t11000 = true := by
  decide +kernel
def t3521 : CertTree := (.branch false t11000 [(1,t11001),(2,t11002),(3,t11003),(5,t11004),(6,t11005),(9,t11006)])
theorem t3521_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,0,3,2,0] [] [] t3521 = true := by
  dsimp only [t3521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11000_ok,t11001_ok,t11002_ok,t11003_ok,t11004_ok,t11005_ok,t11006_ok]
  decide +kernel
def t778 : CertTree := (.advance 7 9 t3521)
theorem t778_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,0,3,2,0] [] [] t778 = true := by
  dsimp only [t778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3521_ok]
  decide +kernel
end Pure11L72
