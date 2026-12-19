import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208466 : CertTree := (.conflictDup 3 6 6 9)
theorem t208466_ok : checkTreeNode 11 72 14 [1,11,0,2,4,13,9,7,3,5] [] [] t208466 = true := by
  decide +kernel
def t208465 : CertTree := (.conflictDup 2 4 7 10)
theorem t208465_ok : checkTreeNode 11 72 14 [1,11,13,2,4,0,9,7,3,5] [] [] t208465 = true := by
  decide +kernel
def t208464 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208464_ok : checkTreeNode 11 72 14 [1,11,0,2,4,0,9,7,3,5] [13] [] t208464 = true := by
  decide +kernel
def t208463 : CertTree := (.conflictDup 4 6 7 10)
theorem t208463_ok : checkTreeNode 11 72 14 [1,10,0,2,4,13,7,9,3,5] [] [] t208463 = true := by
  decide +kernel
def t208462 : CertTree := (.conflictDup 0 3 6 10)
theorem t208462_ok : checkTreeNode 11 72 14 [1,10,13,2,4,0,7,9,3,5] [] [] t208462 = true := by
  decide +kernel
def t208461 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208461_ok : checkTreeNode 11 72 14 [1,10,0,2,4,0,7,9,3,5] [13] [] t208461 = true := by
  decide +kernel
def t185447 : CertTree := (.branch false t208464 [(2,t208465),(5,t208466)])
theorem t185447_ok : checkTreeNode 11 72 13 [1,11,0,2,4,0,9,7,3,5] [] [] t185447 = true := by
  dsimp only [t185447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208464_ok,t208465_ok,t208466_ok]
  decide +kernel
def t185446 : CertTree := (.branch false t208461 [(2,t208462),(5,t208463)])
theorem t185446_ok : checkTreeNode 11 72 13 [1,10,0,2,4,0,7,9,3,5] [] [] t185446 = true := by
  dsimp only [t185446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208461_ok,t208462_ok,t208463_ok]
  decide +kernel
def t185445 : CertTree := (.conflictDup 4 7 7 10)
theorem t185445_ok : checkTreeNode 11 72 13 [1,10,0,2,4,9,7,12,3,5] [] [] t185445 = true := by
  decide +kernel
def t185444 : CertTree := (.conflictDup 1 3 3 7)
theorem t185444_ok : checkTreeNode 11 72 13 [1,10,12,2,4,9,7,0,3,5] [] [] t185444 = true := by
  decide +kernel
def t185443 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185443_ok : checkTreeNode 11 72 13 [1,10,0,2,4,9,7,0,3,5] [12] [] t185443 = true := by
  decide +kernel
def t185442 : CertTree := (.conflictDup 3 6 7 10)
theorem t185442_ok : checkTreeNode 11 72 13 [1,0,9,2,4,12,7,10,3,5] [] [] t185442 = true := by
  decide +kernel
def t185441 : CertTree := (.conflictDup 0 2 7 9)
theorem t185441_ok : checkTreeNode 11 72 13 [1,12,9,2,4,0,7,10,3,5] [] [] t185441 = true := by
  decide +kernel
def t185440 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t185440_ok : checkTreeNode 11 72 13 [1,0,9,2,4,0,7,10,3,5] [12] [] t185440 = true := by
  decide +kernel
def t185439 : CertTree := (.conflictDup 5 7 7 10)
theorem t185439_ok : checkTreeNode 11 72 13 [1,9,0,2,4,12,7,11,3,5] [] [] t185439 = true := by
  decide +kernel
def t185438 : CertTree := (.conflictDup 2 4 7 9)
theorem t185438_ok : checkTreeNode 11 72 13 [1,9,12,2,4,0,7,11,3,5] [] [] t185438 = true := by
  decide +kernel
def t185437 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185437_ok : checkTreeNode 11 72 13 [1,9,0,2,4,0,7,11,3,5] [12] [] t185437 = true := by
  decide +kernel
def t185436 : CertTree := (.conflictDup 4 6 7 9)
theorem t185436_ok : checkTreeNode 11 72 13 [1,9,0,2,4,11,7,12,3,5] [] [] t185436 = true := by
  decide +kernel
def t185435 : CertTree := (.conflictDup 2 5 5 7)
theorem t185435_ok : checkTreeNode 11 72 13 [1,9,12,2,4,11,7,0,3,5] [] [] t185435 = true := by
  decide +kernel
def t185434 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t185434_ok : checkTreeNode 11 72 13 [1,9,0,2,4,11,7,0,3,5] [12] [] t185434 = true := by
  decide +kernel
def t185433 : CertTree := (.conflictDup 4 7 7 10)
theorem t185433_ok : checkTreeNode 11 72 13 [1,8,0,2,4,12,5,11,3,7] [] [] t185433 = true := by
  decide +kernel
def t185432 : CertTree := (.conflictDup 0 3 7 10)
theorem t185432_ok : checkTreeNode 11 72 13 [1,8,12,2,4,0,5,11,3,7] [] [] t185432 = true := by
  decide +kernel
def t185431 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185431_ok : checkTreeNode 11 72 13 [1,8,0,2,4,0,5,11,3,7] [12] [] t185431 = true := by
  decide +kernel
def t185430 : CertTree := (.conflictDup 3 7 7 10)
theorem t185430_ok : checkTreeNode 11 72 13 [1,8,0,2,4,11,5,12,3,7] [] [] t185430 = true := by
  decide +kernel
def t185429 : CertTree := (.conflictDup 1 3 4 7)
theorem t185429_ok : checkTreeNode 11 72 13 [1,8,12,2,4,11,5,0,3,7] [] [] t185429 = true := by
  decide +kernel
def t185428 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185428_ok : checkTreeNode 11 72 13 [1,8,0,2,4,11,5,0,3,7] [12] [] t185428 = true := by
  decide +kernel
def t153676 : CertTree := (.conflictDup 4 6 7 10)
theorem t153676_ok : checkTreeNode 11 72 12 [1,0,0,2,4,11,9,7,3,5] [] [] t153676 = true := by
  decide +kernel
def t153675 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t153675_ok : checkTreeNode 11 72 12 [1,0,11,2,4,0,9,7,3,5] [] [] t153675 = true := by
  decide +kernel
def t153674 : CertTree := (.advance 0 2 t185447)
theorem t153674_ok : checkTreeNode 11 72 12 [1,11,0,2,4,0,9,7,3,5] [] [] t153674 = true := by
  dsimp only [t153674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185447_ok]
  decide +kernel
def t153673 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t153673_ok : checkTreeNode 11 72 12 [1,0,0,2,4,0,9,7,3,5] [11] [] t153673 = true := by
  decide +kernel
def t153672 : CertTree := (.advance 7 9 t185446)
theorem t153672_ok : checkTreeNode 11 72 12 [1,10,0,2,4,0,7,9,3,5] [] [] t153672 = true := by
  dsimp only [t153672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185446_ok]
  decide +kernel
def t153671 : CertTree := (.branch false t185443 [(2,t185444),(7,t185445)])
theorem t153671_ok : checkTreeNode 11 72 12 [1,10,0,2,4,9,7,0,3,5] [] [] t153671 = true := by
  dsimp only [t153671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185443_ok,t185444_ok,t185445_ok]
  decide +kernel
def t153670 : CertTree := (.branch false t185440 [(1,t185441),(5,t185442)])
theorem t153670_ok : checkTreeNode 11 72 12 [1,0,9,2,4,0,7,10,3,5] [] [] t153670 = true := by
  dsimp only [t153670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185440_ok,t185441_ok,t185442_ok]
  decide +kernel
def t153669 : CertTree := (.branch false t185437 [(2,t185438),(5,t185439)])
theorem t153669_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,7,11,3,5] [] [] t153669 = true := by
  dsimp only [t153669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185437_ok,t185438_ok,t185439_ok]
  decide +kernel
def t153668 : CertTree := (.branch false t185434 [(2,t185435),(7,t185436)])
theorem t153668_ok : checkTreeNode 11 72 12 [1,9,0,2,4,11,7,0,3,5] [] [] t153668 = true := by
  dsimp only [t153668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185434_ok,t185435_ok,t185436_ok]
  decide +kernel
def t153667 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153667_ok : checkTreeNode 11 72 12 [1,9,11,2,4,0,7,0,3,5] [] [] t153667 = true := by
  decide +kernel
def t153666 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153666_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,7,0,3,5] [11] [] t153666 = true := by
  decide +kernel
def t153665 : CertTree := (.branch false t185431 [(2,t185432),(5,t185433)])
theorem t153665_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,5,11,3,7] [] [] t153665 = true := by
  dsimp only [t153665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185431_ok,t185432_ok,t185433_ok]
  decide +kernel
def t153664 : CertTree := (.branch false t185428 [(2,t185429),(7,t185430)])
theorem t153664_ok : checkTreeNode 11 72 12 [1,8,0,2,4,11,5,0,3,7] [] [] t153664 = true := by
  dsimp only [t153664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185428_ok,t185429_ok,t185430_ok]
  decide +kernel
def t153663 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153663_ok : checkTreeNode 11 72 12 [1,8,11,2,4,0,5,0,3,7] [] [] t153663 = true := by
  decide +kernel
def t153662 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t153662_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,5,0,3,7] [11] [] t153662 = true := by
  decide +kernel
def t153661 : CertTree := (.conflictDup 3 5 7 9)
theorem t153661_ok : checkTreeNode 11 72 12 [1,0,4,2,11,9,7,10,3,5] [] [] t153661 = true := by
  decide +kernel
def t153660 : CertTree := (.conflictDup 0 4 7 10)
theorem t153660_ok : checkTreeNode 11 72 12 [1,11,4,2,0,9,7,10,3,5] [] [] t153660 = true := by
  decide +kernel
def t153659 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153659_ok : checkTreeNode 11 72 12 [1,0,4,2,0,9,7,10,3,5] [11] [] t153659 = true := by
  decide +kernel
def t153658 : CertTree := (.conflictDup 4 6 7 10)
theorem t153658_ok : checkTreeNode 11 72 12 [1,0,4,2,11,7,9,10,3,5] [] [] t153658 = true := by
  decide +kernel
def t153657 : CertTree := (.conflictDup 0 4 7 10)
theorem t153657_ok : checkTreeNode 11 72 12 [1,11,4,2,0,7,9,10,3,5] [] [] t153657 = true := by
  decide +kernel
def t153656 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153656_ok : checkTreeNode 11 72 12 [1,0,4,2,0,7,9,10,3,5] [11] [] t153656 = true := by
  decide +kernel
def t115898 : CertTree := (.branch false t153673 [(1,t153674),(2,t153675),(5,t153676)])
theorem t115898_ok : checkTreeNode 11 72 11 [1,0,0,2,4,0,9,7,3,5] [] [] t115898 = true := by
  dsimp only [t115898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153673_ok,t153674_ok,t153675_ok,t153676_ok]
  decide +kernel
def t115897 : CertTree := (.conflictDup 5 7 7 10)
theorem t115897_ok : checkTreeNode 11 72 11 [1,0,0,2,4,10,7,9,3,5] [] [] t115897 = true := by
  decide +kernel
def t115896 : CertTree := (.conflictDup 2 4 7 9)
theorem t115896_ok : checkTreeNode 11 72 11 [1,0,10,2,4,0,7,9,3,5] [] [] t115896 = true := by
  decide +kernel
def t115895 : CertTree := (.advance 0 2 t153672)
theorem t115895_ok : checkTreeNode 11 72 11 [1,10,0,2,4,0,7,9,3,5] [] [] t115895 = true := by
  dsimp only [t115895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153672_ok]
  decide +kernel
def t115894 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t115894_ok : checkTreeNode 11 72 11 [1,0,0,2,4,0,7,9,3,5] [10] [] t115894 = true := by
  decide +kernel
def t115893 : CertTree := (.conflictDup 4 6 7 9)
theorem t115893_ok : checkTreeNode 11 72 11 [1,0,0,2,4,9,7,10,3,5] [] [] t115893 = true := by
  decide +kernel
def t115892 : CertTree := (.conflictDup 2 5 5 7)
theorem t115892_ok : checkTreeNode 11 72 11 [1,0,10,2,4,9,7,0,3,5] [] [] t115892 = true := by
  decide +kernel
def t115891 : CertTree := (.advance 0 2 t153671)
theorem t115891_ok : checkTreeNode 11 72 11 [1,10,0,2,4,9,7,0,3,5] [] [] t115891 = true := by
  dsimp only [t115891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153671_ok]
  decide +kernel
def t115890 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t115890_ok : checkTreeNode 11 72 11 [1,0,0,2,4,9,7,0,3,5] [10] [] t115890 = true := by
  decide +kernel
def t115889 : CertTree := (.advance 2 4 t153670)
theorem t115889_ok : checkTreeNode 11 72 11 [1,0,9,2,4,0,7,10,3,5] [] [] t115889 = true := by
  dsimp only [t115889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153670_ok]
  decide +kernel
def t115888 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882)] [])
theorem t115888_ok : checkTreeNode 11 72 11 [1,0,9,2,4,10,7,0,3,5] [] [] t115888 = true := by
  decide +kernel
def t115887 : CertTree := (.conflictDup 0 2 2 4)
theorem t115887_ok : checkTreeNode 11 72 11 [1,10,9,2,4,0,7,0,3,5] [] [] t115887 = true := by
  decide +kernel
def t115886 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t115886_ok : checkTreeNode 11 72 11 [1,0,9,2,4,0,7,0,3,5] [10] [] t115886 = true := by
  decide +kernel
def t115885 : CertTree := (.branch false t153666 [(2,t153667),(5,t153668),(7,t153669)])
theorem t115885_ok : checkTreeNode 11 72 11 [1,9,0,2,4,0,7,0,3,5] [] [] t115885 = true := by
  dsimp only [t115885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153666_ok,t153667_ok,t153668_ok,t153669_ok]
  decide +kernel
def t115884 : CertTree := (.conflictDup 3 6 7 9)
theorem t115884_ok : checkTreeNode 11 72 11 [1,0,0,2,4,7,9,10,3,5] [] [] t115884 = true := by
  decide +kernel
def t115883 : CertTree := (.conflictDup 2 5 5 7)
theorem t115883_ok : checkTreeNode 11 72 11 [1,0,10,2,4,7,9,0,3,5] [] [] t115883 = true := by
  decide +kernel
def t115882 : CertTree := (.conflictDup 0 2 4 6)
theorem t115882_ok : checkTreeNode 11 72 11 [1,10,0,2,4,7,9,0,3,5] [] [] t115882 = true := by
  decide +kernel
def t115881 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t115881_ok : checkTreeNode 11 72 11 [1,0,0,2,4,7,9,0,3,5] [10] [] t115881 = true := by
  decide +kernel
def t115880 : CertTree := (.branch false t153662 [(2,t153663),(5,t153664),(7,t153665)])
theorem t115880_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,5,0,3,7] [] [] t115880 = true := by
  dsimp only [t115880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153662_ok,t153663_ok,t153664_ok,t153665_ok]
  decide +kernel
def t115879 : CertTree := (.conflictDup 5 7 7 10)
theorem t115879_ok : checkTreeNode 11 72 11 [1,0,4,2,0,10,7,9,3,5] [] [] t115879 = true := by
  decide +kernel
def t115878 : CertTree := (.conflictDup 3 5 7 9)
theorem t115878_ok : checkTreeNode 11 72 11 [1,0,4,2,10,0,7,9,3,5] [] [] t115878 = true := by
  decide +kernel
def t115877 : CertTree := (.conflictDup 0 4 7 10)
theorem t115877_ok : checkTreeNode 11 72 11 [1,10,4,2,0,0,7,9,3,5] [] [] t115877 = true := by
  decide +kernel
def t115876 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t115876_ok : checkTreeNode 11 72 11 [1,0,4,2,0,0,7,9,3,5] [10] [] t115876 = true := by
  decide +kernel
def t115875 : CertTree := (.branch false t153659 [(1,t153660),(4,t153661)])
theorem t115875_ok : checkTreeNode 11 72 11 [1,0,4,2,0,9,7,10,3,5] [] [] t115875 = true := by
  dsimp only [t115875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153659_ok,t153660_ok,t153661_ok]
  decide +kernel
def t115874 : CertTree := (.conflictDup 2 5 5 7)
theorem t115874_ok : checkTreeNode 11 72 11 [1,0,4,2,10,9,7,0,3,5] [] [] t115874 = true := by
  decide +kernel
def t115873 : CertTree := (.conflictDup 1 4 5 7)
theorem t115873_ok : checkTreeNode 11 72 11 [1,10,4,2,0,9,7,0,3,5] [] [] t115873 = true := by
  decide +kernel
def t115872 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115872_ok : checkTreeNode 11 72 11 [1,0,4,2,0,9,7,0,3,5] [10] [] t115872 = true := by
  decide +kernel
def t115871 : CertTree := (.conflictDup 5 7 7 10)
theorem t115871_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,10,9,3,5] [] [] t115871 = true := by
  decide +kernel
def t115870 : CertTree := (.conflictDup 4 6 7 10)
theorem t115870_ok : checkTreeNode 11 72 11 [1,0,4,2,10,7,0,9,3,5] [] [] t115870 = true := by
  decide +kernel
def t115869 : CertTree := (.conflictDup 0 4 7 10)
theorem t115869_ok : checkTreeNode 11 72 11 [1,10,4,2,0,7,0,9,3,5] [] [] t115869 = true := by
  decide +kernel
def t115868 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t115868_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,0,9,3,5] [10] [] t115868 = true := by
  decide +kernel
def t115867 : CertTree := (.branch false t153656 [(1,t153657),(4,t153658)])
theorem t115867_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,9,10,3,5] [] [] t115867 = true := by
  dsimp only [t115867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153656_ok,t153657_ok,t153658_ok]
  decide +kernel
def t115866 : CertTree := (.conflictDup 2 5 5 7)
theorem t115866_ok : checkTreeNode 11 72 11 [1,0,4,2,10,7,9,0,3,5] [] [] t115866 = true := by
  decide +kernel
def t115865 : CertTree := (.conflictDup 1 4 5 7)
theorem t115865_ok : checkTreeNode 11 72 11 [1,10,4,2,0,7,9,0,3,5] [] [] t115865 = true := by
  decide +kernel
def t115864 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115864_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,9,0,3,5] [10] [] t115864 = true := by
  decide +kernel
def t77452 : CertTree := (.advance 7 9 t115898)
theorem t77452_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,9,7,3,5] [] [] t77452 = true := by
  dsimp only [t77452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115898_ok]
  decide +kernel
def t77451 : CertTree := (.conflictDup 3 6 7 10)
theorem t77451_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,0,7,3,5] [] [] t77451 = true := by
  decide +kernel
def t77450 : CertTree := (.conflictDup 2 5 7 10)
theorem t77450_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,0,7,3,5] [] [] t77450 = true := by
  decide +kernel
def t77449 : CertTree := (.conflictDup 0 2 7 9)
theorem t77449_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,0,7,3,5] [] [] t77449 = true := by
  decide +kernel
def t77448 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t77448_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,0,7,3,5] [9] [] t77448 = true := by
  decide +kernel
def t77447 : CertTree := (.branch false t115894 [(1,t115895),(2,t115896),(5,t115897)])
theorem t77447_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,7,9,3,5] [] [] t77447 = true := by
  dsimp only [t77447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115894_ok,t115895_ok,t115896_ok,t115897_ok]
  decide +kernel
def t77446 : CertTree := (.branch false t115890 [(1,t115891),(2,t115892),(7,t115893)])
theorem t77446_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,7,0,3,5] [] [] t77446 = true := by
  dsimp only [t77446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115890_ok,t115891_ok,t115892_ok,t115893_ok]
  decide +kernel
def t77445 : CertTree := (.branch false t115886 [(1,t115887),(5,t115888),(7,t115889)])
theorem t77445_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,7,0,3,5] [] [] t77445 = true := by
  dsimp only [t77445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115886_ok,t115887_ok,t115888_ok,t115889_ok]
  decide +kernel
def t77444 : CertTree := (.advance 0 2 t115885)
theorem t77444_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,7,0,3,5] [] [] t77444 = true := by
  dsimp only [t77444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115885_ok]
  decide +kernel
def t77443 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t77443_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,7,0,3,5] [9] [] t77443 = true := by
  decide +kernel
def t77442 : CertTree := (.dual 2 [(1,p 0x3c739848a1082)] [])
theorem t77442_ok : checkTreeNode 11 72 10 [1,0,0,2,4,7,0,9,3,5] [] [] t77442 = true := by
  decide +kernel
def t77441 : CertTree := (.branch false t115881 [(1,t115882),(2,t115883),(7,t115884)])
theorem t77441_ok : checkTreeNode 11 72 10 [1,0,0,2,4,7,9,0,3,5] [] [] t77441 = true := by
  dsimp only [t77441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115881_ok,t115882_ok,t115883_ok,t115884_ok]
  decide +kernel
def t77440 : CertTree := (.conflictDup 2 4 4 6)
theorem t77440_ok : checkTreeNode 11 72 10 [1,0,9,2,4,7,0,0,3,5] [] [] t77440 = true := by
  decide +kernel
def t77439 : CertTree := (.dual 2 [(1,p 0x4c739c20c6),(1,p 0x39ce)] [])
theorem t77439_ok : checkTreeNode 11 72 10 [1,9,0,2,4,7,0,0,3,5] [] [] t77439 = true := by
  decide +kernel
def t77438 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t77438_ok : checkTreeNode 11 72 10 [1,0,0,2,4,7,0,0,3,5] [9] [] t77438 = true := by
  decide +kernel
def t77437 : CertTree := (.conflictDup 4 7 7 10)
theorem t77437_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,5,8,3,7] [] [] t77437 = true := by
  decide +kernel
def t77436 : CertTree := (.conflictDup 2 4 7 9)
theorem t77436_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,5,8,3,7] [] [] t77436 = true := by
  decide +kernel
def t77435 : CertTree := (.conflictDup 0 2 8 10)
theorem t77435_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,5,8,3,7] [] [] t77435 = true := by
  decide +kernel
def t77434 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77434_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,5,8,3,7] [9] [] t77434 = true := by
  decide +kernel
def t77433 : CertTree := (.advance 8 10 t115880)
theorem t77433_ok : checkTreeNode 11 72 10 [1,8,0,2,4,0,5,0,3,7] [] [] t77433 = true := by
  dsimp only [t77433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115880_ok]
  decide +kernel
def t77432 : CertTree := (.branch false t115876 [(1,t115877),(4,t115878),(5,t115879)])
theorem t77432_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,7,9,3,5] [] [] t77432 = true := by
  dsimp only [t77432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115876_ok,t115877_ok,t115878_ok,t115879_ok]
  decide +kernel
def t77431 : CertTree := (.branch false t115872 [(1,t115873),(4,t115874),(7,t115875)])
theorem t77431_ok : checkTreeNode 11 72 10 [1,0,4,2,0,9,7,0,3,5] [] [] t77431 = true := by
  dsimp only [t77431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115872_ok,t115873_ok,t115874_ok,t115875_ok]
  decide +kernel
def t77430 : CertTree := (.dual 10002 [(714,p 0x2a520e4c731439881cc3162882),(715,p 0x1529071e318a18c4122082)] [])
theorem t77430_ok : checkTreeNode 11 72 10 [1,0,4,2,9,0,7,0,3,5] [] [] t77430 = true := by
  decide +kernel
def t77429 : CertTree := (.dual 10000 [(3333,p 0x12840f2c52902946),(3334,p 0x318c)] [])
theorem t77429_ok : checkTreeNode 11 72 10 [1,9,4,2,0,0,7,0,3,5] [] [] t77429 = true := by
  decide +kernel
def t77428 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77428_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,7,0,3,5] [9] [] t77428 = true := by
  decide +kernel
def t77427 : CertTree := (.branch false t115868 [(1,t115869),(4,t115870),(6,t115871)])
theorem t77427_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,0,9,3,5] [] [] t77427 = true := by
  dsimp only [t77427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115868_ok,t115869_ok,t115870_ok,t115871_ok]
  decide +kernel
def t77426 : CertTree := (.branch false t115864 [(1,t115865),(4,t115866),(7,t115867)])
theorem t77426_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,9,0,3,5] [] [] t77426 = true := by
  dsimp only [t77426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115864_ok,t115865_ok,t115866_ok,t115867_ok]
  decide +kernel
def t77425 : CertTree := (.dual 10002 [(833,p 0xaaa41cc1ce5122082),(834,p 0xaa639cc1ce5122082)] [])
theorem t77425_ok : checkTreeNode 11 72 10 [1,0,4,2,9,7,0,0,3,5] [] [] t77425 = true := by
  decide +kernel
def t77424 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t77424_ok : checkTreeNode 11 72 10 [1,9,4,2,0,7,0,0,3,5] [] [] t77424 = true := by
  decide +kernel
def t77423 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77423_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,0,0,3,5] [9] [] t77423 = true := by
  decide +kernel
def t44313 : CertTree := (.branch false t77448 [(1,t77449),(2,t77450),(5,t77451),(6,t77452)])
theorem t44313_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,0,7,3,5] [] [] t44313 = true := by
  dsimp only [t44313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77448_ok,t77449_ok,t77450_ok,t77451_ok,t77452_ok]
  decide +kernel
def t44312 : CertTree := (.branch false t77443 [(1,t77444),(2,t77445),(5,t77446),(7,t77447)])
theorem t44312_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,7,0,3,5] [] [] t44312 = true := by
  dsimp only [t44312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77443_ok,t77444_ok,t77445_ok,t77446_ok,t77447_ok]
  decide +kernel
def t44311 : CertTree := (.branch false t77438 [(1,t77439),(2,t77440),(6,t77441),(7,t77442)])
theorem t44311_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,0,0,3,5] [] [] t44311 = true := by
  dsimp only [t44311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77438_ok,t77439_ok,t77440_ok,t77441_ok,t77442_ok]
  decide +kernel
def t44310 : CertTree := (.branch false t77434 [(1,t77435),(2,t77436),(5,t77437)])
theorem t44310_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,5,8,3,7] [] [] t44310 = true := by
  dsimp only [t44310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77434_ok,t77435_ok,t77436_ok,t77437_ok]
  decide +kernel
def t44309 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t44309_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,5,0,3,7] [] [] t44309 = true := by
  decide +kernel
def t44308 : CertTree := (.conflictDup 2 4 8 10)
theorem t44308_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,5,0,3,7] [] [] t44308 = true := by
  decide +kernel
def t44307 : CertTree := (.advance 0 2 t77433)
theorem t44307_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,5,0,3,7] [] [] t44307 = true := by
  dsimp only [t44307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77433_ok]
  decide +kernel
def t44306 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t44306_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,5,0,3,7] [8] [] t44306 = true := by
  decide +kernel
def t44305 : CertTree := (.branch false t77428 [(1,t77429),(4,t77430),(5,t77431),(7,t77432)])
theorem t44305_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,7,0,3,5] [] [] t44305 = true := by
  dsimp only [t44305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77428_ok,t77429_ok,t77430_ok,t77431_ok,t77432_ok]
  decide +kernel
def t44304 : CertTree := (.branch false t77423 [(1,t77424),(4,t77425),(6,t77426),(7,t77427)])
theorem t44304_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,0,0,3,5] [] [] t44304 = true := by
  dsimp only [t44304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77423_ok,t77424_ok,t77425_ok,t77426_ok,t77427_ok]
  decide +kernel
def t21710 : CertTree := (.advance 8 10 t44313)
theorem t21710_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,7,3,5] [] [] t21710 = true := by
  dsimp only [t21710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44313_ok]
  decide +kernel
def t21709 : CertTree := (.advance 8 10 t44312)
theorem t21709_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,7,0,3,5] [] [] t21709 = true := by
  dsimp only [t21709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44312_ok]
  decide +kernel
def t21708 : CertTree := (.advance 8 10 t44311)
theorem t21708_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,0,0,3,5] [] [] t21708 = true := by
  dsimp only [t21708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44311_ok]
  decide +kernel
def t21707 : CertTree := (.dual 8 [(1,p 0x5553c7314398818c3162882),(1,p 0x99e318c)] [])
theorem t21707_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,0,0,3,5] [] [] t21707 = true := by
  decide +kernel
def t21706 : CertTree := (.conflictDup 0 2 8 10)
theorem t21706_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,0,0,3,5] [] [] t21706 = true := by
  decide +kernel
def t21705 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t21705_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,0,3,5] [7] [] t21705 = true := by
  decide +kernel
def t21704 : CertTree := (.dual 10000 [(3333,p 0x2668c628631058a1082),(1667,p 0xa1082)] [])
theorem t21704_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,5,3,7] [] [] t21704 = true := by
  decide +kernel
def t21703 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c98e62873105962082),(666,p 0x15294914a40a51c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t21703_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,7,5,3,0] [] [] t21703 = true := by
  decide +kernel
def t21702 : CertTree := (.dual 50 [(2,p 0x15294914a41528e612728939069a2882),(1,p 0x15294914a41520e60e72873906962882),(2,p 0x15294914a4151ce60e72873905962882),(3,p 0x54a5241084),(5,p 0xa5281084),(17,p 0x5294)] [])
theorem t21702_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,0,5,3,0] [] [] t21702 = true := by
  decide +kernel
def t21701 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t21701_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,0,5,3,0] [] [] t21701 = true := by
  decide +kernel
def t21700 : CertTree := (.conflictDup 0 2 7 9)
theorem t21700_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,0,5,3,0] [] [] t21700 = true := by
  decide +kernel
def t21699 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t21699_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,5,3,0] [7] [] t21699 = true := by
  decide +kernel
def t21698 : CertTree := (.branch false t44306 [(1,t44307),(2,t44308),(5,t44309),(7,t44310)])
theorem t21698_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,5,0,3,7] [] [] t21698 = true := by
  dsimp only [t21698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44306_ok,t44307_ok,t44308_ok,t44309_ok,t44310_ok]
  decide +kernel
def t21697 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c98e62873105962082),(666,p 0x15294914a40a51c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t21697_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,5,7,3,0] [] [] t21697 = true := by
  decide +kernel
def t21696 : CertTree := (.dual 9999 [(667,p 0x54a524a9483894185962082),(666,p 0x54a524a9483884185922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t21696_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,5,0,3,0] [] [] t21696 = true := by
  decide +kernel
def t21695 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4c731439881cc3162882),(1153,p 0xa94a495250722318a18c4122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t21695_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,5,0,3,0] [] [] t21695 = true := by
  decide +kernel
def t21694 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t21694_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,5,0,3,0] [] [] t21694 = true := by
  decide +kernel
def t21693 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t21693_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,5,0,3,0] [7] [] t21693 = true := by
  decide +kernel
def t21692 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t21692_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,0,7,3,5] [] [] t21692 = true := by
  decide +kernel
def t21691 : CertTree := (.advance 8 10 t44305)
theorem t21691_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,7,0,3,5] [] [] t21691 = true := by
  dsimp only [t21691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44305_ok]
  decide +kernel
def t21690 : CertTree := (.advance 8 10 t44304)
theorem t21690_ok : checkTreeNode 11 72 8 [1,0,4,2,0,7,0,0,3,5] [] [] t21690 = true := by
  dsimp only [t21690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44304_ok]
  decide +kernel
def t21689 : CertTree := (.dual 8 [(1,p 0x5553c7314398818c3162882),(1,p 0x99e318c)] [])
theorem t21689_ok : checkTreeNode 11 72 8 [1,0,4,2,7,0,0,0,3,5] [] [] t21689 = true := by
  decide +kernel
def t21688 : CertTree := (.conflictDup 0 2 8 10)
theorem t21688_ok : checkTreeNode 11 72 8 [1,7,4,2,0,0,0,0,3,5] [] [] t21688 = true := by
  decide +kernel
def t21687 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t21687_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,0,0,3,5] [7] [] t21687 = true := by
  decide +kernel
def t8148 : CertTree := (.branch false t21705 [(1,t21706),(2,t21707),(5,t21708),(6,t21709),(7,t21710)])
theorem t8148_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,0,0,3,5] [] [] t8148 = true := by
  dsimp only [t8148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21705_ok,t21706_ok,t21707_ok,t21708_ok,t21709_ok,t21710_ok]
  decide +kernel
def t8147 : CertTree := (.branch false t21699 [(1,t21700),(2,t21701),(5,t21702),(6,t21703),(9,t21704)])
theorem t8147_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,0,5,3,0] [] [] t8147 = true := by
  dsimp only [t8147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21699_ok,t21700_ok,t21701_ok,t21702_ok,t21703_ok,t21704_ok]
  decide +kernel
def t8146 : CertTree := (.branch false t21693 [(1,t21694),(2,t21695),(5,t21696),(7,t21697),(9,t21698)])
theorem t8146_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,5,0,3,0] [] [] t8146 = true := by
  dsimp only [t8146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21693_ok,t21694_ok,t21695_ok,t21696_ok,t21697_ok,t21698_ok]
  decide +kernel
def t8145 : CertTree := (.branch false t21687 [(1,t21688),(4,t21689),(5,t21690),(6,t21691),(7,t21692)])
theorem t8145_ok : checkTreeNode 11 72 7 [1,0,4,2,0,0,0,0,3,5] [] [] t8145 = true := by
  dsimp only [t8145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21687_ok,t21688_ok,t21689_ok,t21690_ok,t21691_ok,t21692_ok]
  decide +kernel
def t2397 : CertTree := (.advance 3 5 t8148)
theorem t2397_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,0,3,5] [] [] t2397 = true := by
  dsimp only [t2397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8148_ok]
  decide +kernel
def t2396 : CertTree := (.advance 3 5 t8147)
theorem t2396_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,5,3,0] [] [] t2396 = true := by
  dsimp only [t2396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8147_ok]
  decide +kernel
def t2395 : CertTree := (.advance 3 5 t8146)
theorem t2395_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,5,0,3,0] [] [] t2395 = true := by
  dsimp only [t2395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8146_ok]
  decide +kernel
def t2394 : CertTree := (.dual 10004 [(650,p 0x2a529255528e612728939069a3082),(73,p 0x2a529254f1ce60e728739069a3082),(606,p 0x2a52924c739c48a1082),(58,p 0xa94a48942048a1082),(607,p 0x1529490a1082)] [])
theorem t2394_ok : checkTreeNode 11 72 6 [1,0,0,2,4,5,0,0,3,0] [] [] t2394 = true := by
  decide +kernel
def t2393 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882)] [])
theorem t2393_ok : checkTreeNode 11 72 6 [1,0,5,2,4,0,0,0,3,0] [] [] t2393 = true := by
  decide +kernel
def t2392 : CertTree := (.conflictDup 0 2 3 5)
theorem t2392_ok : checkTreeNode 11 72 6 [1,5,0,2,4,0,0,0,3,0] [] [] t2392 = true := by
  decide +kernel
def t2391 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t2391_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,0,3,0] [5] [] t2391 = true := by
  decide +kernel
def t2390 : CertTree := (.advance 2 4 t8145)
theorem t2390_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,0,0,3,5] [] [] t2390 = true := by
  dsimp only [t2390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8145_ok]
  decide +kernel
def t2389 : CertTree := (.dual 10002 [(833,p 0x2a529229482a89e314818a3122082),(834,p 0x2a529229482689a314814a3122082),(416,p 0x5294)] [])
theorem t2389_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,0,5,3,0] [] [] t2389 = true := by
  decide +kernel
def t2388 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t2388_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,5,0,3,0] [] [] t2388 = true := by
  decide +kernel
def t2387 : CertTree := (.dual 10000 [(385,p 0x2a529255524e61e39481ca3162882),(1153,p 0x2a529255320e61a314814a3122082),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t2387_ok : checkTreeNode 11 72 6 [1,0,4,2,0,5,0,0,3,0] [] [] t2387 = true := by
  decide +kernel
def t2386 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882)] [])
theorem t2386_ok : checkTreeNode 11 72 6 [1,0,4,2,5,0,0,0,3,0] [] [] t2386 = true := by
  decide +kernel
def t2385 : CertTree := (.conflictDup 0 2 2 4)
theorem t2385_ok : checkTreeNode 11 72 6 [1,5,4,2,0,0,0,0,3,0] [] [] t2385 = true := by
  decide +kernel
def t2384 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a3162882),(2,p 0x54a524aaa89e314814a3122082),(2,p 0x2a529254f3cd14a40e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t2384_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,0,0,3,0] [5] [] t2384 = true := by
  decide +kernel
def t492 : CertTree := (.branch false t2391 [(1,t2392),(2,t2393),(5,t2394),(6,t2395),(7,t2396),(9,t2397)])
theorem t492_ok : checkTreeNode 11 72 5 [1,0,0,2,4,0,0,0,3,0] [] [] t492 = true := by
  dsimp only [t492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2391_ok,t2392_ok,t2393_ok,t2394_ok,t2395_ok,t2396_ok,t2397_ok]
  decide +kernel
def t491 : CertTree := (.branch false t2384 [(1,t2385),(4,t2386),(5,t2387),(6,t2388),(7,t2389),(9,t2390)])
theorem t491_ok : checkTreeNode 11 72 5 [1,0,4,2,0,0,0,0,3,0] [] [] t491 = true := by
  dsimp only [t491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2384_ok,t2385_ok,t2386_ok,t2387_ok,t2388_ok,t2389_ok,t2390_ok]
  decide +kernel
end Pure11L72
