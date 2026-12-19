import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222119 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t222119_ok : checkTreeNode 11 72 15 [1,0,7,4,5,14,3,10,2,6] [] [] t222119 = true := by
  decide +kernel
def t222118 : CertTree := (.conflictDup 1 3 6 10)
theorem t222118_ok : checkTreeNode 11 72 15 [1,14,7,4,5,0,3,10,2,6] [] [] t222118 = true := by
  decide +kernel
def t222117 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t222117_ok : checkTreeNode 11 72 15 [1,0,7,4,5,0,3,10,2,6] [14] [] t222117 = true := by
  decide +kernel
def t211660 : CertTree := (.conflictDup 3 6 6 9)
theorem t211660_ok : checkTreeNode 11 72 14 [1,10,0,4,8,6,3,13,2,5] [] [] t211660 = true := by
  decide +kernel
def t211659 : CertTree := (.conflictDup 2 4 4 7)
theorem t211659_ok : checkTreeNode 11 72 14 [1,10,13,4,8,6,3,0,2,5] [] [] t211659 = true := by
  decide +kernel
def t211658 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211658_ok : checkTreeNode 11 72 14 [1,10,0,4,8,6,3,0,2,5] [13] [] t211658 = true := by
  decide +kernel
def t211657 : CertTree := (.conflictDup 0 4 6 10)
theorem t211657_ok : checkTreeNode 11 72 14 [1,10,8,4,0,6,3,13,2,5] [] [] t211657 = true := by
  decide +kernel
def t211656 : CertTree := (.conflictDup 1 4 4 7)
theorem t211656_ok : checkTreeNode 11 72 14 [1,10,8,4,13,6,3,0,2,5] [] [] t211656 = true := by
  decide +kernel
def t211655 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t211655_ok : checkTreeNode 11 72 14 [1,10,8,4,0,6,3,0,2,5] [13] [] t211655 = true := by
  decide +kernel
def t211654 : CertTree := (.branch false t222117 [(1,t222118),(5,t222119)])
theorem t211654_ok : checkTreeNode 11 72 14 [1,0,7,4,5,0,3,10,2,6] [] [] t211654 = true := by
  dsimp only [t211654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222117_ok,t222118_ok,t222119_ok]
  decide +kernel
def t211653 : CertTree := (.conflictDup 0 4 7 10)
theorem t211653_ok : checkTreeNode 11 72 14 [1,11,5,4,0,7,3,13,2,6] [] [] t211653 = true := by
  decide +kernel
def t211652 : CertTree := (.conflictDup 1 4 4 6)
theorem t211652_ok : checkTreeNode 11 72 14 [1,11,5,4,13,7,3,0,2,6] [] [] t211652 = true := by
  decide +kernel
def t211651 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211651_ok : checkTreeNode 11 72 14 [1,11,5,4,0,7,3,0,2,6] [13] [] t211651 = true := by
  decide +kernel
def t211650 : CertTree := (.conflictDup 3 7 7 10)
theorem t211650_ok : checkTreeNode 11 72 14 [1,5,0,4,7,9,3,13,2,8] [] [] t211650 = true := by
  decide +kernel
def t211649 : CertTree := (.conflictDup 0 3 4 7)
theorem t211649_ok : checkTreeNode 11 72 14 [1,5,13,4,7,9,3,0,2,8] [] [] t211649 = true := by
  decide +kernel
def t211648 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211648_ok : checkTreeNode 11 72 14 [1,5,0,4,7,9,3,0,2,8] [13] [] t211648 = true := by
  decide +kernel
def t191028 : CertTree := (.branch false t211658 [(2,t211659),(7,t211660)])
theorem t191028_ok : checkTreeNode 11 72 13 [1,10,0,4,8,6,3,0,2,5] [] [] t191028 = true := by
  dsimp only [t191028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211658_ok,t211659_ok,t211660_ok]
  decide +kernel
def t191027 : CertTree := (.branch false t211655 [(4,t211656),(7,t211657)])
theorem t191027_ok : checkTreeNode 11 72 13 [1,10,8,4,0,6,3,0,2,5] [] [] t191027 = true := by
  dsimp only [t191027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211655_ok,t211656_ok,t211657_ok]
  decide +kernel
def t191026 : CertTree := (.conflictDup 4 6 7 10)
theorem t191026_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,3,11,2,5] [] [] t191026 = true := by
  decide +kernel
def t191025 : CertTree := (.conflictDup 0 3 6 10)
theorem t191025_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,3,11,2,5] [] [] t191025 = true := by
  decide +kernel
def t191024 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191024_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,3,11,2,5] [12] [] t191024 = true := by
  decide +kernel
def t191023 : CertTree := (.conflictDup 5 7 7 9)
theorem t191023_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,3,12,2,5] [] [] t191023 = true := by
  decide +kernel
def t191022 : CertTree := (.conflictDup 1 3 4 7)
theorem t191022_ok : checkTreeNode 11 72 13 [1,8,12,4,6,11,3,0,2,5] [] [] t191022 = true := by
  decide +kernel
def t191021 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t191021_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,3,0,2,5] [12] [] t191021 = true := by
  decide +kernel
def t191020 : CertTree := (.conflictDup 1 3 7 10)
theorem t191020_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,3,12,2,5] [] [] t191020 = true := by
  decide +kernel
def t191019 : CertTree := (.conflictDup 2 4 5 7)
theorem t191019_ok : checkTreeNode 11 72 13 [1,8,11,4,6,12,3,0,2,5] [] [] t191019 = true := by
  decide +kernel
def t191018 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t191018_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,3,0,2,5] [12] [] t191018 = true := by
  decide +kernel
def t191017 : CertTree := (.advance 6 8 t211654)
theorem t191017_ok : checkTreeNode 11 72 13 [1,0,7,4,5,0,3,10,2,6] [] [] t191017 = true := by
  dsimp only [t191017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211654_ok]
  decide +kernel
def t191016 : CertTree := (.conflictDup 3 6 7 10)
theorem t191016_ok : checkTreeNode 11 72 13 [1,6,0,4,5,12,3,11,2,8] [] [] t191016 = true := by
  decide +kernel
def t191015 : CertTree := (.conflictDup 2 5 7 10)
theorem t191015_ok : checkTreeNode 11 72 13 [1,6,12,4,5,0,3,11,2,8] [] [] t191015 = true := by
  decide +kernel
def t191014 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191014_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,3,11,2,8] [12] [] t191014 = true := by
  decide +kernel
def t191013 : CertTree := (.conflictDup 5 7 7 9)
theorem t191013_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,3,12,2,8] [] [] t191013 = true := by
  decide +kernel
def t191012 : CertTree := (.conflictDup 0 3 4 7)
theorem t191012_ok : checkTreeNode 11 72 13 [1,6,12,4,5,11,3,0,2,8] [] [] t191012 = true := by
  decide +kernel
def t191011 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191011_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,3,0,2,8] [12] [] t191011 = true := by
  decide +kernel
def t191010 : CertTree := (.branch false t211651 [(4,t211652),(7,t211653)])
theorem t191010_ok : checkTreeNode 11 72 13 [1,11,5,4,0,7,3,0,2,6] [] [] t191010 = true := by
  dsimp only [t191010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211651_ok,t211652_ok,t211653_ok]
  decide +kernel
def t191009 : CertTree := (.conflictDup 4 7 7 10)
theorem t191009_ok : checkTreeNode 11 72 13 [1,5,0,4,10,8,3,12,2,7] [] [] t191009 = true := by
  decide +kernel
def t191008 : CertTree := (.conflictDup 1 4 4 7)
theorem t191008_ok : checkTreeNode 11 72 13 [1,5,12,4,10,8,3,0,2,7] [] [] t191008 = true := by
  decide +kernel
def t191007 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191007_ok : checkTreeNode 11 72 13 [1,5,0,4,10,8,3,0,2,7] [12] [] t191007 = true := by
  decide +kernel
def t191006 : CertTree := (.conflictDup 2 4 7 9)
theorem t191006_ok : checkTreeNode 11 72 13 [1,5,10,4,0,8,3,12,2,7] [] [] t191006 = true := by
  decide +kernel
def t191005 : CertTree := (.conflictDup 0 4 4 6)
theorem t191005_ok : checkTreeNode 11 72 13 [1,5,10,4,12,8,3,0,2,7] [] [] t191005 = true := by
  decide +kernel
def t191004 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191004_ok : checkTreeNode 11 72 13 [1,5,10,4,0,8,3,0,2,7] [12] [] t191004 = true := by
  decide +kernel
def t191003 : CertTree := (.branch false t211648 [(2,t211649),(7,t211650)])
theorem t191003_ok : checkTreeNode 11 72 13 [1,5,0,4,7,9,3,0,2,8] [] [] t191003 = true := by
  dsimp only [t191003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211648_ok,t211649_ok,t211650_ok]
  decide +kernel
def t161410 : CertTree := (.advance 3 5 t191028)
theorem t161410_ok : checkTreeNode 11 72 12 [1,10,0,4,8,6,3,0,2,5] [] [] t161410 = true := by
  dsimp only [t161410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191028_ok]
  decide +kernel
def t161409 : CertTree := (.conflictDup 4 6 6 9)
theorem t161409_ok : checkTreeNode 11 72 12 [1,0,8,4,10,6,3,11,2,5] [] [] t161409 = true := by
  decide +kernel
def t161408 : CertTree := (.conflictDup 1 3 4 7)
theorem t161408_ok : checkTreeNode 11 72 12 [1,11,8,4,10,6,3,0,2,5] [] [] t161408 = true := by
  decide +kernel
def t161407 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161407_ok : checkTreeNode 11 72 12 [1,0,8,4,10,6,3,0,2,5] [11] [] t161407 = true := by
  decide +kernel
def t161406 : CertTree := (.advance 2 4 t191027)
theorem t161406_ok : checkTreeNode 11 72 12 [1,10,8,4,0,6,3,0,2,5] [] [] t161406 = true := by
  dsimp only [t161406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191027_ok]
  decide +kernel
def t161405 : CertTree := (.branch false t191024 [(2,t191025),(5,t191026)])
theorem t161405_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,3,11,2,5] [] [] t161405 = true := by
  dsimp only [t161405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191024_ok,t191025_ok,t191026_ok]
  decide +kernel
def t161404 : CertTree := (.branch false t191021 [(2,t191022),(7,t191023)])
theorem t161404_ok : checkTreeNode 11 72 12 [1,8,0,4,6,11,3,0,2,5] [] [] t161404 = true := by
  dsimp only [t161404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191021_ok,t191022_ok,t191023_ok]
  decide +kernel
def t161403 : CertTree := (.branch false t191018 [(5,t191019),(7,t191020)])
theorem t161403_ok : checkTreeNode 11 72 12 [1,8,11,4,6,0,3,0,2,5] [] [] t161403 = true := by
  dsimp only [t161403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191018_ok,t191019_ok,t191020_ok]
  decide +kernel
def t161402 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t161402_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,3,0,2,5] [11] [] t161402 = true := by
  decide +kernel
def t161401 : CertTree := (.conflictDup 1 4 7 10)
theorem t161401_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,3,11,2,5] [] [] t161401 = true := by
  decide +kernel
def t161400 : CertTree := (.conflictDup 1 3 5 7)
theorem t161400_ok : checkTreeNode 11 72 12 [1,8,6,4,0,11,3,0,2,5] [] [] t161400 = true := by
  decide +kernel
def t161399 : CertTree := (.conflictDup 0 3 3 5)
theorem t161399_ok : checkTreeNode 11 72 12 [1,8,6,4,11,0,3,0,2,5] [] [] t161399 = true := by
  decide +kernel
def t161398 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t161398_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,3,0,2,5] [11] [] t161398 = true := by
  decide +kernel
def t161397 : CertTree := (.advance 7 9 t191017)
theorem t161397_ok : checkTreeNode 11 72 12 [1,0,7,4,5,0,3,10,2,6] [] [] t161397 = true := by
  dsimp only [t161397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191017_ok]
  decide +kernel
def t161396 : CertTree := (.branch false t191014 [(2,t191015),(5,t191016)])
theorem t161396_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,3,11,2,8] [] [] t161396 = true := by
  dsimp only [t161396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191014_ok,t191015_ok,t191016_ok]
  decide +kernel
def t161395 : CertTree := (.branch false t191011 [(2,t191012),(7,t191013)])
theorem t161395_ok : checkTreeNode 11 72 12 [1,6,0,4,5,11,3,0,2,8] [] [] t161395 = true := by
  dsimp only [t161395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191011_ok,t191012_ok,t191013_ok]
  decide +kernel
def t161394 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161394_ok : checkTreeNode 11 72 12 [1,6,11,4,5,0,3,0,2,8] [] [] t161394 = true := by
  decide +kernel
def t161393 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t161393_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,3,0,2,8] [11] [] t161393 = true := by
  decide +kernel
def t161392 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t161392_ok : checkTreeNode 11 72 12 [1,0,5,4,0,7,3,11,2,6] [] [] t161392 = true := by
  decide +kernel
def t161391 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t161391_ok : checkTreeNode 11 72 12 [1,0,5,4,11,7,3,0,2,6] [] [] t161391 = true := by
  decide +kernel
def t161390 : CertTree := (.advance 0 2 t191010)
theorem t161390_ok : checkTreeNode 11 72 12 [1,11,5,4,0,7,3,0,2,6] [] [] t161390 = true := by
  dsimp only [t161390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191010_ok]
  decide +kernel
def t161389 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t161389_ok : checkTreeNode 11 72 12 [1,0,5,4,0,7,3,0,2,6] [11] [] t161389 = true := by
  decide +kernel
def t161388 : CertTree := (.branch false t191007 [(2,t191008),(7,t191009)])
theorem t161388_ok : checkTreeNode 11 72 12 [1,5,0,4,10,8,3,0,2,7] [] [] t161388 = true := by
  dsimp only [t161388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191007_ok,t191008_ok,t191009_ok]
  decide +kernel
def t161387 : CertTree := (.branch false t191004 [(4,t191005),(7,t191006)])
theorem t161387_ok : checkTreeNode 11 72 12 [1,5,10,4,0,8,3,0,2,7] [] [] t161387 = true := by
  dsimp only [t161387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191004_ok,t191005_ok,t191006_ok]
  decide +kernel
def t161386 : CertTree := (.conflictDup 5 7 7 9)
theorem t161386_ok : checkTreeNode 11 72 12 [1,5,0,4,8,10,3,11,2,7] [] [] t161386 = true := by
  decide +kernel
def t161385 : CertTree := (.conflictDup 0 4 4 7)
theorem t161385_ok : checkTreeNode 11 72 12 [1,5,11,4,8,10,3,0,2,7] [] [] t161385 = true := by
  decide +kernel
def t161384 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t161384_ok : checkTreeNode 11 72 12 [1,5,0,4,8,10,3,0,2,7] [11] [] t161384 = true := by
  decide +kernel
def t161383 : CertTree := (.advance 5 7 t191003)
theorem t161383_ok : checkTreeNode 11 72 12 [1,5,0,4,7,9,3,0,2,8] [] [] t161383 = true := by
  dsimp only [t161383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191003_ok]
  decide +kernel
def t125047 : CertTree := (.conflictDup 4 7 7 10)
theorem t125047_ok : checkTreeNode 11 72 11 [1,0,0,4,8,6,3,10,2,5] [] [] t125047 = true := by
  decide +kernel
def t125046 : CertTree := (.conflictDup 2 4 4 6)
theorem t125046_ok : checkTreeNode 11 72 11 [1,0,10,4,8,6,3,0,2,5] [] [] t125046 = true := by
  decide +kernel
def t125045 : CertTree := (.advance 0 2 t161410)
theorem t125045_ok : checkTreeNode 11 72 11 [1,10,0,4,8,6,3,0,2,5] [] [] t125045 = true := by
  dsimp only [t125045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161410_ok]
  decide +kernel
def t125044 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t125044_ok : checkTreeNode 11 72 11 [1,0,0,4,8,6,3,0,2,5] [10] [] t125044 = true := by
  decide +kernel
def t125043 : CertTree := (.conflictDup 2 4 7 9)
theorem t125043_ok : checkTreeNode 11 72 11 [1,0,8,4,0,6,3,10,2,5] [] [] t125043 = true := by
  decide +kernel
def t125042 : CertTree := (.branch false t161407 [(1,t161408),(7,t161409)])
theorem t125042_ok : checkTreeNode 11 72 11 [1,0,8,4,10,6,3,0,2,5] [] [] t125042 = true := by
  dsimp only [t125042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161407_ok,t161408_ok,t161409_ok]
  decide +kernel
def t125041 : CertTree := (.advance 0 2 t161406)
theorem t125041_ok : checkTreeNode 11 72 11 [1,10,8,4,0,6,3,0,2,5] [] [] t125041 = true := by
  dsimp only [t125041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161406_ok]
  decide +kernel
def t125040 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125040_ok : checkTreeNode 11 72 11 [1,0,8,4,0,6,3,0,2,5] [10] [] t125040 = true := by
  decide +kernel
def t125039 : CertTree := (.branch false t161402 [(2,t161403),(5,t161404),(7,t161405)])
theorem t125039_ok : checkTreeNode 11 72 11 [1,8,0,4,6,0,3,0,2,5] [] [] t125039 = true := by
  dsimp only [t125039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161402_ok,t161403_ok,t161404_ok,t161405_ok]
  decide +kernel
def t125038 : CertTree := (.branch false t161398 [(4,t161399),(5,t161400),(7,t161401)])
theorem t125038_ok : checkTreeNode 11 72 11 [1,8,6,4,0,0,3,0,2,5] [] [] t125038 = true := by
  dsimp only [t125038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161398_ok,t161399_ok,t161400_ok,t161401_ok]
  decide +kernel
def t125037 : CertTree := (.advance 2 4 t161397)
theorem t125037_ok : checkTreeNode 11 72 11 [1,0,7,4,5,0,3,10,2,6] [] [] t125037 = true := by
  dsimp only [t125037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161397_ok]
  decide +kernel
def t125036 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125036_ok : checkTreeNode 11 72 11 [1,0,7,4,5,10,3,0,2,6] [] [] t125036 = true := by
  decide +kernel
def t125035 : CertTree := (.conflictDup 0 2 2 4)
theorem t125035_ok : checkTreeNode 11 72 11 [1,10,7,4,5,0,3,0,2,6] [] [] t125035 = true := by
  decide +kernel
def t125034 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t125034_ok : checkTreeNode 11 72 11 [1,0,7,4,5,0,3,0,2,6] [10] [] t125034 = true := by
  decide +kernel
def t125033 : CertTree := (.branch false t161393 [(2,t161394),(5,t161395),(7,t161396)])
theorem t125033_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,3,0,2,8] [] [] t125033 = true := by
  dsimp only [t125033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161393_ok,t161394_ok,t161395_ok,t161396_ok]
  decide +kernel
def t125032 : CertTree := (.branch false t161389 [(1,t161390),(4,t161391),(7,t161392)])
theorem t125032_ok : checkTreeNode 11 72 11 [1,0,5,4,0,7,3,0,2,6] [] [] t125032 = true := by
  dsimp only [t125032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161389_ok,t161390_ok,t161391_ok,t161392_ok]
  decide +kernel
def t125031 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t125031_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,3,10,2,7] [] [] t125031 = true := by
  decide +kernel
def t125030 : CertTree := (.advance 5 7 t161388)
theorem t125030_ok : checkTreeNode 11 72 11 [1,5,0,4,10,8,3,0,2,7] [] [] t125030 = true := by
  dsimp only [t125030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161388_ok]
  decide +kernel
def t125029 : CertTree := (.advance 5 7 t161387)
theorem t125029_ok : checkTreeNode 11 72 11 [1,5,10,4,0,8,3,0,2,7] [] [] t125029 = true := by
  dsimp only [t125029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161387_ok]
  decide +kernel
def t125028 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t125028_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,3,0,2,7] [10] [] t125028 = true := by
  decide +kernel
def t125027 : CertTree := (.conflictDup 3 5 7 9)
theorem t125027_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,3,10,2,7] [] [] t125027 = true := by
  decide +kernel
def t125026 : CertTree := (.branch false t161384 [(2,t161385),(7,t161386)])
theorem t125026_ok : checkTreeNode 11 72 11 [1,5,0,4,8,10,3,0,2,7] [] [] t125026 = true := by
  dsimp only [t125026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161384_ok,t161385_ok,t161386_ok]
  decide +kernel
def t125025 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t125025_ok : checkTreeNode 11 72 11 [1,5,10,4,8,0,3,0,2,7] [] [] t125025 = true := by
  decide +kernel
def t125024 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t125024_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,3,0,2,7] [10] [] t125024 = true := by
  decide +kernel
def t125023 : CertTree := (.conflictDup 2 4 7 9)
theorem t125023_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,3,10,2,7] [] [] t125023 = true := by
  decide +kernel
def t125022 : CertTree := (.conflictDup 1 3 5 7)
theorem t125022_ok : checkTreeNode 11 72 11 [1,5,8,4,0,10,3,0,2,7] [] [] t125022 = true := by
  decide +kernel
def t125021 : CertTree := (.conflictDup 0 3 3 5)
theorem t125021_ok : checkTreeNode 11 72 11 [1,5,8,4,10,0,3,0,2,7] [] [] t125021 = true := by
  decide +kernel
def t125020 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125020_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,3,0,2,7] [10] [] t125020 = true := by
  decide +kernel
def t125019 : CertTree := (.advance 3 5 t161383)
theorem t125019_ok : checkTreeNode 11 72 11 [1,5,0,4,7,9,3,0,2,8] [] [] t125019 = true := by
  dsimp only [t125019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161383_ok]
  decide +kernel
def t86128 : CertTree := (.branch false t125044 [(1,t125045),(2,t125046),(7,t125047)])
theorem t86128_ok : checkTreeNode 11 72 10 [1,0,0,4,8,6,3,0,2,5] [] [] t86128 = true := by
  dsimp only [t86128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125044_ok,t125045_ok,t125046_ok,t125047_ok]
  decide +kernel
def t86127 : CertTree := (.branch false t125040 [(1,t125041),(4,t125042),(7,t125043)])
theorem t86127_ok : checkTreeNode 11 72 10 [1,0,8,4,0,6,3,0,2,5] [] [] t86127 = true := by
  dsimp only [t86127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125040_ok,t125041_ok,t125042_ok,t125043_ok]
  decide +kernel
def t86126 : CertTree := (.conflictDup 5 7 7 9)
theorem t86126_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,3,9,2,5] [] [] t86126 = true := by
  decide +kernel
def t86125 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t86125_ok : checkTreeNode 11 72 10 [1,0,9,4,6,8,3,0,2,5] [] [] t86125 = true := by
  decide +kernel
def t86124 : CertTree := (.conflictDup 0 2 3 5)
theorem t86124_ok : checkTreeNode 11 72 10 [1,9,0,4,6,8,3,0,2,5] [] [] t86124 = true := by
  decide +kernel
def t86123 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86123_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,3,0,2,5] [9] [] t86123 = true := by
  decide +kernel
def t86122 : CertTree := (.conflictDup 2 4 6 8)
theorem t86122_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,3,9,2,5] [] [] t86122 = true := by
  decide +kernel
def t86121 : CertTree := (.conflictDup 2 4 5 7)
theorem t86121_ok : checkTreeNode 11 72 10 [1,0,8,4,6,9,3,0,2,5] [] [] t86121 = true := by
  decide +kernel
def t86120 : CertTree := (.conflictDup 0 2 3 5)
theorem t86120_ok : checkTreeNode 11 72 10 [1,9,8,4,6,0,3,0,2,5] [] [] t86120 = true := by
  decide +kernel
def t86119 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86119_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,3,0,2,5] [9] [] t86119 = true := by
  decide +kernel
def t86118 : CertTree := (.advance 3 5 t125039)
theorem t86118_ok : checkTreeNode 11 72 10 [1,8,0,4,6,0,3,0,2,5] [] [] t86118 = true := by
  dsimp only [t86118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125039_ok]
  decide +kernel
def t86117 : CertTree := (.conflictDup 5 7 7 9)
theorem t86117_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,3,9,2,5] [] [] t86117 = true := by
  decide +kernel
def t86116 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t86116_ok : checkTreeNode 11 72 10 [1,0,6,4,9,8,3,0,2,5] [] [] t86116 = true := by
  decide +kernel
def t86115 : CertTree := (.conflictDup 0 2 2 4)
theorem t86115_ok : checkTreeNode 11 72 10 [1,9,6,4,0,8,3,0,2,5] [] [] t86115 = true := by
  decide +kernel
def t86114 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86114_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,3,0,2,5] [9] [] t86114 = true := by
  decide +kernel
def t86113 : CertTree := (.conflictDup 3 5 6 8)
theorem t86113_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,3,9,2,5] [] [] t86113 = true := by
  decide +kernel
def t86112 : CertTree := (.conflictDup 3 5 5 7)
theorem t86112_ok : checkTreeNode 11 72 10 [1,0,6,4,8,9,3,0,2,5] [] [] t86112 = true := by
  decide +kernel
def t86111 : CertTree := (.conflictDup 0 2 2 4)
theorem t86111_ok : checkTreeNode 11 72 10 [1,9,6,4,8,0,3,0,2,5] [] [] t86111 = true := by
  decide +kernel
def t86110 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86110_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,3,0,2,5] [9] [] t86110 = true := by
  decide +kernel
def t86109 : CertTree := (.advance 2 4 t125038)
theorem t86109_ok : checkTreeNode 11 72 10 [1,8,6,4,0,0,3,0,2,5] [] [] t86109 = true := by
  dsimp only [t86109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125038_ok]
  decide +kernel
def t86108 : CertTree := (.branch false t125034 [(1,t125035),(5,t125036),(7,t125037)])
theorem t86108_ok : checkTreeNode 11 72 10 [1,0,7,4,5,0,3,0,2,6] [] [] t86108 = true := by
  dsimp only [t86108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125034_ok,t125035_ok,t125036_ok,t125037_ok]
  decide +kernel
def t86107 : CertTree := (.advance 8 10 t125033)
theorem t86107_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,3,0,2,8] [] [] t86107 = true := by
  dsimp only [t86107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125033_ok]
  decide +kernel
def t86106 : CertTree := (.advance 5 7 t125032)
theorem t86106_ok : checkTreeNode 11 72 10 [1,0,5,4,0,7,3,0,2,6] [] [] t86106 = true := by
  dsimp only [t86106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125032_ok]
  decide +kernel
def t86105 : CertTree := (.branch false t125028 [(2,t125029),(4,t125030),(7,t125031)])
theorem t86105_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,3,0,2,7] [] [] t86105 = true := by
  dsimp only [t86105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125028_ok,t125029_ok,t125030_ok,t125031_ok]
  decide +kernel
def t86104 : CertTree := (.branch false t125024 [(2,t125025),(5,t125026),(7,t125027)])
theorem t86104_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,3,0,2,7] [] [] t86104 = true := by
  dsimp only [t86104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125024_ok,t125025_ok,t125026_ok,t125027_ok]
  decide +kernel
def t86103 : CertTree := (.branch false t125020 [(4,t125021),(5,t125022),(7,t125023)])
theorem t86103_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,3,0,2,7] [] [] t86103 = true := by
  dsimp only [t86103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125020_ok,t125021_ok,t125022_ok,t125023_ok]
  decide +kernel
def t86102 : CertTree := (.conflictDup 3 5 7 9)
theorem t86102_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,3,9,2,8] [] [] t86102 = true := by
  decide +kernel
def t86101 : CertTree := (.advance 8 10 t125019)
theorem t86101_ok : checkTreeNode 11 72 10 [1,5,0,4,7,9,3,0,2,8] [] [] t86101 = true := by
  dsimp only [t86101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125019_ok]
  decide +kernel
def t86100 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t86100_ok : checkTreeNode 11 72 10 [1,5,9,4,7,0,3,0,2,8] [] [] t86100 = true := by
  decide +kernel
def t86099 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t86099_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,3,0,2,8] [9] [] t86099 = true := by
  decide +kernel
def t51720 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t51720_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,3,8,2,5] [] [] t51720 = true := by
  decide +kernel
def t51719 : CertTree := (.advance 5 7 t86128)
theorem t51719_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,3,0,2,5] [] [] t51719 = true := by
  dsimp only [t51719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86128_ok]
  decide +kernel
def t51718 : CertTree := (.advance 5 7 t86127)
theorem t51718_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,3,0,2,5] [] [] t51718 = true := by
  dsimp only [t51718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86127_ok]
  decide +kernel
def t51717 : CertTree := (.conflictDup 0 2 5 7)
theorem t51717_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,3,0,2,5] [] [] t51717 = true := by
  decide +kernel
def t51716 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51716_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,3,0,2,5] [8] [] t51716 = true := by
  decide +kernel
def t51715 : CertTree := (.conflictDup 3 5 7 9)
theorem t51715_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,3,8,2,5] [] [] t51715 = true := by
  decide +kernel
def t51714 : CertTree := (.branch false t86123 [(1,t86124),(2,t86125),(7,t86126)])
theorem t51714_ok : checkTreeNode 11 72 9 [1,0,0,4,6,8,3,0,2,5] [] [] t51714 = true := by
  dsimp only [t51714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86123_ok,t86124_ok,t86125_ok,t86126_ok]
  decide +kernel
def t51713 : CertTree := (.branch false t86119 [(1,t86120),(5,t86121),(7,t86122)])
theorem t51713_ok : checkTreeNode 11 72 9 [1,0,8,4,6,0,3,0,2,5] [] [] t51713 = true := by
  dsimp only [t51713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86119_ok,t86120_ok,t86121_ok,t86122_ok]
  decide +kernel
def t51712 : CertTree := (.advance 0 2 t86118)
theorem t51712_ok : checkTreeNode 11 72 9 [1,8,0,4,6,0,3,0,2,5] [] [] t51712 = true := by
  dsimp only [t51712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86118_ok]
  decide +kernel
def t51711 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51711_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,3,0,2,5] [8] [] t51711 = true := by
  decide +kernel
def t51710 : CertTree := (.conflictDup 2 4 7 9)
theorem t51710_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,3,8,2,5] [] [] t51710 = true := by
  decide +kernel
def t51709 : CertTree := (.branch false t86114 [(1,t86115),(4,t86116),(7,t86117)])
theorem t51709_ok : checkTreeNode 11 72 9 [1,0,6,4,0,8,3,0,2,5] [] [] t51709 = true := by
  dsimp only [t51709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86114_ok,t86115_ok,t86116_ok,t86117_ok]
  decide +kernel
def t51708 : CertTree := (.branch false t86110 [(1,t86111),(5,t86112),(7,t86113)])
theorem t51708_ok : checkTreeNode 11 72 9 [1,0,6,4,8,0,3,0,2,5] [] [] t51708 = true := by
  dsimp only [t51708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86110_ok,t86111_ok,t86112_ok,t86113_ok]
  decide +kernel
def t51707 : CertTree := (.advance 0 2 t86109)
theorem t51707_ok : checkTreeNode 11 72 9 [1,8,6,4,0,0,3,0,2,5] [] [] t51707 = true := by
  dsimp only [t51707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86109_ok]
  decide +kernel
def t51706 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t51706_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,3,0,2,5] [8] [] t51706 = true := by
  decide +kernel
def t51705 : CertTree := (.advance 3 5 t86108)
theorem t51705_ok : checkTreeNode 11 72 9 [1,0,7,4,5,0,3,0,2,6] [] [] t51705 = true := by
  dsimp only [t51705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86108_ok]
  decide +kernel
def t51704 : CertTree := (.advance 3 5 t86107)
theorem t51704_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,3,0,2,8] [] [] t51704 = true := by
  dsimp only [t51704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86107_ok]
  decide +kernel
def t51703 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51703_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,3,8,2,0] [] [] t51703 = true := by
  decide +kernel
def t51702 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t51702_ok : checkTreeNode 11 72 9 [1,6,0,4,5,8,3,0,2,0] [] [] t51702 = true := by
  decide +kernel
def t51701 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51701_ok : checkTreeNode 11 72 9 [1,6,8,4,5,0,3,0,2,0] [] [] t51701 = true := by
  decide +kernel
def t51700 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51700_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,3,0,2,0] [8] [] t51700 = true := by
  decide +kernel
def t51699 : CertTree := (.advance 2 4 t86106)
theorem t51699_ok : checkTreeNode 11 72 9 [1,0,5,4,0,7,3,0,2,6] [] [] t51699 = true := by
  dsimp only [t51699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86106_ok]
  decide +kernel
def t51698 : CertTree := (.dual 4 [(1,p 0x796294824318818c2),(2,p 0x1a294a)] [])
theorem t51698_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,3,8,2,7] [] [] t51698 = true := by
  decide +kernel
def t51697 : CertTree := (.advance 8 10 t86105)
theorem t51697_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,3,0,2,7] [] [] t51697 = true := by
  dsimp only [t51697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86105_ok]
  decide +kernel
def t51696 : CertTree := (.advance 8 10 t86104)
theorem t51696_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,3,0,2,7] [] [] t51696 = true := by
  dsimp only [t51696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86104_ok]
  decide +kernel
def t51695 : CertTree := (.advance 8 10 t86103)
theorem t51695_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,3,0,2,7] [] [] t51695 = true := by
  dsimp only [t51695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86103_ok]
  decide +kernel
def t51694 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51694_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,3,0,2,7] [8] [] t51694 = true := by
  decide +kernel
def t51693 : CertTree := (.conflictDup 5 7 8 10)
theorem t51693_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,3,0,2,8] [] [] t51693 = true := by
  decide +kernel
def t51692 : CertTree := (.conflictDup 5 7 7 9)
theorem t51692_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,3,8,2,0] [] [] t51692 = true := by
  decide +kernel
def t51691 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t51691_ok : checkTreeNode 11 72 9 [1,5,0,4,8,7,3,0,2,0] [] [] t51691 = true := by
  decide +kernel
def t51690 : CertTree := (.dual 4 [(1,p 0xa94a49325071a2948),(1,p 0x54a524294a)] [])
theorem t51690_ok : checkTreeNode 11 72 9 [1,5,8,4,0,7,3,0,2,0] [] [] t51690 = true := by
  decide +kernel
def t51689 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51689_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,3,0,2,0] [8] [] t51689 = true := by
  decide +kernel
def t51688 : CertTree := (.branch false t86099 [(2,t86100),(5,t86101),(7,t86102)])
theorem t51688_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,3,0,2,8] [] [] t51688 = true := by
  dsimp only [t51688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86099_ok,t86100_ok,t86101_ok,t86102_ok]
  decide +kernel
def t51687 : CertTree := (.conflictDup 3 5 6 8)
theorem t51687_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,3,8,2,0] [] [] t51687 = true := by
  decide +kernel
def t51686 : CertTree := (.conflictDup 3 5 5 7)
theorem t51686_ok : checkTreeNode 11 72 9 [1,5,0,4,7,8,3,0,2,0] [] [] t51686 = true := by
  decide +kernel
def t51685 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51685_ok : checkTreeNode 11 72 9 [1,5,8,4,7,0,3,0,2,0] [] [] t51685 = true := by
  decide +kernel
def t51684 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51684_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,3,0,2,0] [8] [] t51684 = true := by
  decide +kernel
def t26537 : CertTree := (.branch false t51716 [(1,t51717),(2,t51718),(4,t51719),(7,t51720)])
theorem t26537_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,3,0,2,5] [] [] t26537 = true := by
  dsimp only [t26537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51716_ok,t51717_ok,t51718_ok,t51719_ok,t51720_ok]
  decide +kernel
def t26536 : CertTree := (.branch false t51711 [(1,t51712),(2,t51713),(5,t51714),(7,t51715)])
theorem t26536_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,3,0,2,5] [] [] t26536 = true := by
  dsimp only [t26536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51711_ok,t51712_ok,t51713_ok,t51714_ok,t51715_ok]
  decide +kernel
def t26535 : CertTree := (.branch false t51706 [(1,t51707),(4,t51708),(5,t51709),(7,t51710)])
theorem t26535_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,3,0,2,5] [] [] t26535 = true := by
  dsimp only [t26535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51706_ok,t51707_ok,t51708_ok,t51709_ok,t51710_ok]
  decide +kernel
def t26534 : CertTree := (.conflictDup 3 5 7 9)
theorem t26534_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,3,7,2,6] [] [] t26534 = true := by
  decide +kernel
def t26533 : CertTree := (.dual 10001 [(313,p 0x2a520e290614828941079a3082),(312,p 0x15290714830a41479a3082),(1875,p 0x842038a1082)] [])
theorem t26533_ok : checkTreeNode 11 72 8 [1,0,0,4,5,7,3,0,2,6] [] [] t26533 = true := by
  decide +kernel
def t26532 : CertTree := (.advance 8 10 t51705)
theorem t26532_ok : checkTreeNode 11 72 8 [1,0,7,4,5,0,3,0,2,6] [] [] t26532 = true := by
  dsimp only [t26532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51705_ok]
  decide +kernel
def t26531 : CertTree := (.conflictDup 0 2 8 10)
theorem t26531_ok : checkTreeNode 11 72 8 [1,7,0,4,5,0,3,0,2,6] [] [] t26531 = true := by
  decide +kernel
def t26530 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t26530_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,3,0,2,6] [7] [] t26530 = true := by
  decide +kernel
def t26529 : CertTree := (.branch false t51700 [(2,t51701),(5,t51702),(7,t51703),(9,t51704)])
theorem t26529_ok : checkTreeNode 11 72 8 [1,6,0,4,5,0,3,0,2,0] [] [] t26529 = true := by
  dsimp only [t26529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51700_ok,t51701_ok,t51702_ok,t51703_ok,t51704_ok]
  decide +kernel
def t26528 : CertTree := (.conflictDup 2 4 7 9)
theorem t26528_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,3,7,2,6] [] [] t26528 = true := by
  decide +kernel
def t26527 : CertTree := (.advance 8 10 t51699)
theorem t26527_ok : checkTreeNode 11 72 8 [1,0,5,4,0,7,3,0,2,6] [] [] t26527 = true := by
  dsimp only [t26527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51699_ok]
  decide +kernel
def t26526 : CertTree := (.dual 20 [(1,p 0x2a520e4c731439881cc3162882),(2,p 0x1529071e398a18c4122082)] [])
theorem t26526_ok : checkTreeNode 11 72 8 [1,0,5,4,7,0,3,0,2,6] [] [] t26526 = true := by
  decide +kernel
def t26525 : CertTree := (.conflictDup 0 2 8 10)
theorem t26525_ok : checkTreeNode 11 72 8 [1,7,5,4,0,0,3,0,2,6] [] [] t26525 = true := by
  decide +kernel
def t26524 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t26524_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,3,0,2,6] [7] [] t26524 = true := by
  decide +kernel
def t26523 : CertTree := (.branch false t51694 [(2,t51695),(4,t51696),(5,t51697),(7,t51698)])
theorem t26523_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,3,0,2,7] [] [] t26523 = true := by
  dsimp only [t26523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51694_ok,t51695_ok,t51696_ok,t51697_ok,t51698_ok]
  decide +kernel
def t26522 : CertTree := (.dual 9 [(1,p 0x15294914a40a51c99e31482c418820c2),(1,p 0x15294914a40d2c529020c6),(1,p 0x1529491a294a)] [])
theorem t26522_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,3,7,2,0] [] [] t26522 = true := by
  decide +kernel
def t26521 : CertTree := (.branch false t51689 [(2,t51690),(4,t51691),(7,t51692),(9,t51693)])
theorem t26521_ok : checkTreeNode 11 72 8 [1,5,0,4,0,7,3,0,2,0] [] [] t26521 = true := by
  dsimp only [t26521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51689_ok,t51690_ok,t51691_ok,t51692_ok,t51693_ok]
  decide +kernel
def t26520 : CertTree := (.branch false t51684 [(2,t51685),(5,t51686),(7,t51687),(9,t51688)])
theorem t26520_ok : checkTreeNode 11 72 8 [1,5,0,4,7,0,3,0,2,0] [] [] t26520 = true := by
  dsimp only [t26520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51684_ok,t51685_ok,t51686_ok,t51687_ok,t51688_ok]
  decide +kernel
def t26519 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t26519_ok : checkTreeNode 11 72 8 [1,5,7,4,0,0,3,0,2,0] [] [] t26519 = true := by
  decide +kernel
def t26518 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t26518_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,3,0,2,0] [7] [] t26518 = true := by
  decide +kernel
def t10949 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t10949_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,3,6,2,5] [] [] t10949 = true := by
  decide +kernel
def t10948 : CertTree := (.advance 8 10 t26537)
theorem t10948_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,3,0,2,5] [] [] t10948 = true := by
  dsimp only [t10948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26537_ok]
  decide +kernel
def t10947 : CertTree := (.advance 8 10 t26536)
theorem t10947_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,3,0,2,5] [] [] t10947 = true := by
  dsimp only [t10947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26536_ok]
  decide +kernel
def t10946 : CertTree := (.advance 8 10 t26535)
theorem t10946_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,3,0,2,5] [] [] t10946 = true := by
  dsimp only [t10946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26535_ok]
  decide +kernel
def t10945 : CertTree := (.conflictDup 0 2 8 10)
theorem t10945_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,3,0,2,5] [] [] t10945 = true := by
  decide +kernel
def t10944 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t10944_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,3,0,2,5] [6] [] t10944 = true := by
  decide +kernel
def t10943 : CertTree := (.conflictDup 5 7 8 10)
theorem t10943_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,3,0,2,6] [] [] t10943 = true := by
  decide +kernel
def t10942 : CertTree := (.conflictDup 5 7 7 9)
theorem t10942_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,3,6,2,0] [] [] t10942 = true := by
  decide +kernel
def t10941 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t10941_ok : checkTreeNode 11 72 7 [1,0,0,4,6,5,3,0,2,0] [] [] t10941 = true := by
  decide +kernel
def t10940 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10940_ok : checkTreeNode 11 72 7 [1,0,6,4,0,5,3,0,2,0] [] [] t10940 = true := by
  decide +kernel
def t10939 : CertTree := (.dual 10003 [(1429,p 0x1529492a4a0e25061e39482c418820c2),(5714,p 0x5294)] [])
theorem t10939_ok : checkTreeNode 11 72 7 [1,6,0,4,0,5,3,0,2,0] [] [] t10939 = true := by
  decide +kernel
def t10938 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10938_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,3,0,2,0] [6] [] t10938 = true := by
  decide +kernel
def t10937 : CertTree := (.branch false t26530 [(1,t26531),(2,t26532),(5,t26533),(7,t26534)])
theorem t10937_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,3,0,2,6] [] [] t10937 = true := by
  dsimp only [t10937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26530_ok,t26531_ok,t26532_ok,t26533_ok,t26534_ok]
  decide +kernel
def t10936 : CertTree := (.conflictDup 3 5 6 8)
theorem t10936_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,3,6,2,0] [] [] t10936 = true := by
  decide +kernel
def t10935 : CertTree := (.conflictDup 3 5 5 7)
theorem t10935_ok : checkTreeNode 11 72 7 [1,0,0,4,5,6,3,0,2,0] [] [] t10935 = true := by
  decide +kernel
def t10934 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10934_ok : checkTreeNode 11 72 7 [1,0,6,4,5,0,3,0,2,0] [] [] t10934 = true := by
  decide +kernel
def t10933 : CertTree := (.advance 0 2 t26529)
theorem t10933_ok : checkTreeNode 11 72 7 [1,6,0,4,5,0,3,0,2,0] [] [] t10933 = true := by
  dsimp only [t10933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26529_ok]
  decide +kernel
def t10932 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t10932_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,3,0,2,0] [6] [] t10932 = true := by
  decide +kernel
def t10931 : CertTree := (.branch false t26524 [(1,t26525),(4,t26526),(5,t26527),(7,t26528)])
theorem t10931_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,3,0,2,6] [] [] t10931 = true := by
  dsimp only [t10931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26524_ok,t26525_ok,t26526_ok,t26527_ok,t26528_ok]
  decide +kernel
def t10930 : CertTree := (.conflictDup 2 4 6 8)
theorem t10930_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,3,6,2,0] [] [] t10930 = true := by
  decide +kernel
def t10929 : CertTree := (.conflictDup 2 4 5 7)
theorem t10929_ok : checkTreeNode 11 72 7 [1,0,5,4,0,6,3,0,2,0] [] [] t10929 = true := by
  decide +kernel
def t10928 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10928_ok : checkTreeNode 11 72 7 [1,0,5,4,6,0,3,0,2,0] [] [] t10928 = true := by
  decide +kernel
def t10927 : CertTree := (.dual 10 [(1,p 0x54a524992838f3c52902946),(3,p 0xa94a49121071e294a),(2,p 0xa528294a)] [])
theorem t10927_ok : checkTreeNode 11 72 7 [1,6,5,4,0,0,3,0,2,0] [] [] t10927 = true := by
  decide +kernel
def t10926 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10926_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,3,0,2,0] [6] [] t10926 = true := by
  decide +kernel
def t10925 : CertTree := (.branch false t26518 [(2,t26519),(4,t26520),(5,t26521),(7,t26522),(9,t26523)])
theorem t10925_ok : checkTreeNode 11 72 7 [1,5,0,4,0,0,3,0,2,0] [] [] t10925 = true := by
  dsimp only [t10925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26518_ok,t26519_ok,t26520_ok,t26521_ok,t26522_ok,t26523_ok]
  decide +kernel
def t3497 : CertTree := (.branch false t10944 [(1,t10945),(2,t10946),(4,t10947),(5,t10948),(7,t10949)])
theorem t3497_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,3,0,2,5] [] [] t3497 = true := by
  dsimp only [t3497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10944_ok,t10945_ok,t10946_ok,t10947_ok,t10948_ok,t10949_ok]
  decide +kernel
def t3496 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t3496_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,3,5,2,0] [] [] t3496 = true := by
  decide +kernel
def t3495 : CertTree := (.branch false t10938 [(1,t10939),(2,t10940),(4,t10941),(7,t10942),(9,t10943)])
theorem t3495_ok : checkTreeNode 11 72 6 [1,0,0,4,0,5,3,0,2,0] [] [] t3495 = true := by
  dsimp only [t3495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10938_ok,t10939_ok,t10940_ok,t10941_ok,t10942_ok,t10943_ok]
  decide +kernel
def t3494 : CertTree := (.branch false t10932 [(1,t10933),(2,t10934),(5,t10935),(7,t10936),(9,t10937)])
theorem t3494_ok : checkTreeNode 11 72 6 [1,0,0,4,5,0,3,0,2,0] [] [] t3494 = true := by
  dsimp only [t3494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10932_ok,t10933_ok,t10934_ok,t10935_ok,t10936_ok,t10937_ok]
  decide +kernel
def t3493 : CertTree := (.branch false t10926 [(1,t10927),(4,t10928),(5,t10929),(7,t10930),(9,t10931)])
theorem t3493_ok : checkTreeNode 11 72 6 [1,0,5,4,0,0,3,0,2,0] [] [] t3493 = true := by
  dsimp only [t3493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10926_ok,t10927_ok,t10928_ok,t10929_ok,t10930_ok,t10931_ok]
  decide +kernel
def t3492 : CertTree := (.advance 0 2 t10925)
theorem t3492_ok : checkTreeNode 11 72 6 [1,5,0,4,0,0,3,0,2,0] [] [] t3492 = true := by
  dsimp only [t3492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10925_ok]
  decide +kernel
def t3491 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t3491_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,3,0,2,0] [5] [] t3491 = true := by
  decide +kernel
def t769 : CertTree := (.branch false t3491 [(1,t3492),(2,t3493),(4,t3494),(5,t3495),(7,t3496),(9,t3497)])
theorem t769_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,3,0,2,0] [] [] t769 = true := by
  dsimp only [t769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3491_ok,t3492_ok,t3493_ok,t3494_ok,t3495_ok,t3496_ok,t3497_ok]
  decide +kernel
end Pure11L72
