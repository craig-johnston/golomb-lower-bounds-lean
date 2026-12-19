import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228286 : CertTree := (.conflictDup 2 5 7 10)
theorem t228286_ok : checkTreeNode 11 72 16 [2,7,15,3,1,12,10,8,6,5] [] [] t228286 = true := by
  decide +kernel
def t228285 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228285_ok : checkTreeNode 11 72 16 [2,7,0,3,1,12,10,8,6,5] [15] [] t228285 = true := by
  decide +kernel
def t225369 : CertTree := (.branch false t228285 [(2,t228286)])
theorem t225369_ok : checkTreeNode 11 72 15 [2,7,0,3,1,12,10,8,6,5] [] [] t225369 = true := by
  dsimp only [t225369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228285_ok,t228286_ok]
  decide +kernel
def t219304 : CertTree := (.advance 7 9 t225369)
theorem t219304_ok : checkTreeNode 11 72 14 [2,7,0,3,1,12,10,8,6,5] [] [] t219304 = true := by
  dsimp only [t219304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225369_ok]
  decide +kernel
def t205937 : CertTree := (.conflictDup 4 6 7 9)
theorem t205937_ok : checkTreeNode 11 72 13 [2,8,0,3,1,12,9,7,6,5] [] [] t205937 = true := by
  decide +kernel
def t205936 : CertTree := (.conflictDup 0 3 6 9)
theorem t205936_ok : checkTreeNode 11 72 13 [2,8,12,3,1,0,9,7,6,5] [] [] t205936 = true := by
  decide +kernel
def t205935 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205935_ok : checkTreeNode 11 72 13 [2,8,0,3,1,0,9,7,6,5] [12] [] t205935 = true := by
  decide +kernel
def t205934 : CertTree := (.advance 4 6 t219304)
theorem t205934_ok : checkTreeNode 11 72 13 [2,7,0,3,1,12,10,8,6,5] [] [] t205934 = true := by
  dsimp only [t205934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219304_ok]
  decide +kernel
def t205933 : CertTree := (.conflictDup 1 3 7 10)
theorem t205933_ok : checkTreeNode 11 72 13 [2,7,12,3,1,0,10,8,6,5] [] [] t205933 = true := by
  decide +kernel
def t205932 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205932_ok : checkTreeNode 11 72 13 [2,7,0,3,1,0,10,8,6,5] [12] [] t205932 = true := by
  decide +kernel
def t205931 : CertTree := (.conflictDup 4 7 7 10)
theorem t205931_ok : checkTreeNode 11 72 13 [2,7,0,3,1,12,8,10,6,5] [] [] t205931 = true := by
  decide +kernel
def t205930 : CertTree := (.conflictDup 0 3 7 10)
theorem t205930_ok : checkTreeNode 11 72 13 [2,7,12,3,1,0,8,10,6,5] [] [] t205930 = true := by
  decide +kernel
def t205929 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205929_ok : checkTreeNode 11 72 13 [2,7,0,3,1,0,8,10,6,5] [12] [] t205929 = true := by
  decide +kernel
def t205928 : CertTree := (.conflictDup 4 6 7 9)
theorem t205928_ok : checkTreeNode 11 72 13 [2,7,0,3,1,12,10,8,5,6] [] [] t205928 = true := by
  decide +kernel
def t205927 : CertTree := (.conflictDup 1 3 7 10)
theorem t205927_ok : checkTreeNode 11 72 13 [2,7,12,3,1,0,10,8,5,6] [] [] t205927 = true := by
  decide +kernel
def t205926 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205926_ok : checkTreeNode 11 72 13 [2,7,0,3,1,0,10,8,5,6] [12] [] t205926 = true := by
  decide +kernel
def t181121 : CertTree := (.branch false t205935 [(2,t205936),(5,t205937)])
theorem t181121_ok : checkTreeNode 11 72 12 [2,8,0,3,1,0,9,7,6,5] [] [] t181121 = true := by
  dsimp only [t181121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205935_ok,t205936_ok,t205937_ok]
  decide +kernel
def t181120 : CertTree := (.branch false t205932 [(2,t205933),(5,t205934)])
theorem t181120_ok : checkTreeNode 11 72 12 [2,7,0,3,1,0,10,8,6,5] [] [] t181120 = true := by
  dsimp only [t181120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205932_ok,t205933_ok,t205934_ok]
  decide +kernel
def t181119 : CertTree := (.branch false t205929 [(2,t205930),(5,t205931)])
theorem t181119_ok : checkTreeNode 11 72 12 [2,7,0,3,1,0,8,10,6,5] [] [] t181119 = true := by
  dsimp only [t181119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205929_ok,t205930_ok,t205931_ok]
  decide +kernel
def t181118 : CertTree := (.branch false t205926 [(2,t205927),(5,t205928)])
theorem t181118_ok : checkTreeNode 11 72 12 [2,7,0,3,1,0,10,8,5,6] [] [] t181118 = true := by
  dsimp only [t181118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205926_ok,t205927_ok,t205928_ok]
  decide +kernel
def t147509 : CertTree := (.advance 8 10 t181121)
theorem t147509_ok : checkTreeNode 11 72 11 [2,8,0,3,1,0,9,7,6,5] [] [] t147509 = true := by
  dsimp only [t147509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181121_ok]
  decide +kernel
def t147508 : CertTree := (.advance 8 10 t181120)
theorem t147508_ok : checkTreeNode 11 72 11 [2,7,0,3,1,0,10,8,6,5] [] [] t147508 = true := by
  dsimp only [t147508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181120_ok]
  decide +kernel
def t147507 : CertTree := (.conflictDup 4 6 8 10)
theorem t147507_ok : checkTreeNode 11 72 11 [2,7,0,3,1,10,0,8,6,5] [] [] t147507 = true := by
  decide +kernel
def t147506 : CertTree := (.conflictDup 0 3 7 10)
theorem t147506_ok : checkTreeNode 11 72 11 [2,7,10,3,1,0,0,8,6,5] [] [] t147506 = true := by
  decide +kernel
def t147505 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147505_ok : checkTreeNode 11 72 11 [2,7,0,3,1,0,0,8,6,5] [10] [] t147505 = true := by
  decide +kernel
def t147504 : CertTree := (.advance 8 10 t181119)
theorem t147504_ok : checkTreeNode 11 72 11 [2,7,0,3,1,0,8,10,6,5] [] [] t147504 = true := by
  dsimp only [t147504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181119_ok]
  decide +kernel
def t147503 : CertTree := (.conflictDup 4 6 8 10)
theorem t147503_ok : checkTreeNode 11 72 11 [2,7,0,3,1,10,8,0,6,5] [] [] t147503 = true := by
  decide +kernel
def t147502 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t147502_ok : checkTreeNode 11 72 11 [2,7,10,3,1,0,8,0,6,5] [] [] t147502 = true := by
  decide +kernel
def t147501 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147501_ok : checkTreeNode 11 72 11 [2,7,0,3,1,0,8,0,6,5] [10] [] t147501 = true := by
  decide +kernel
def t147500 : CertTree := (.advance 8 10 t181118)
theorem t147500_ok : checkTreeNode 11 72 11 [2,7,0,3,1,0,10,8,5,6] [] [] t147500 = true := by
  dsimp only [t147500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181118_ok]
  decide +kernel
def t147499 : CertTree := (.conflictDup 4 6 8 10)
theorem t147499_ok : checkTreeNode 11 72 11 [2,7,0,3,1,10,0,8,5,6] [] [] t147499 = true := by
  decide +kernel
def t147498 : CertTree := (.conflictDup 0 3 7 10)
theorem t147498_ok : checkTreeNode 11 72 11 [2,7,10,3,1,0,0,8,5,6] [] [] t147498 = true := by
  decide +kernel
def t147497 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147497_ok : checkTreeNode 11 72 11 [2,7,0,3,1,0,0,8,5,6] [10] [] t147497 = true := by
  decide +kernel
def t108228 : CertTree := (.advance 0 2 t147509)
theorem t108228_ok : checkTreeNode 11 72 10 [2,8,0,3,1,0,9,7,6,5] [] [] t108228 = true := by
  dsimp only [t108228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147509_ok]
  decide +kernel
def t108227 : CertTree := (.conflictDup 3 6 7 9)
theorem t108227_ok : checkTreeNode 11 72 10 [2,8,0,3,1,9,0,7,6,5] [] [] t108227 = true := by
  decide +kernel
def t108226 : CertTree := (.conflictDup 2 5 7 9)
theorem t108226_ok : checkTreeNode 11 72 10 [2,8,9,3,1,0,0,7,6,5] [] [] t108226 = true := by
  decide +kernel
def t108225 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108225_ok : checkTreeNode 11 72 10 [2,8,0,3,1,0,0,7,6,5] [9] [] t108225 = true := by
  decide +kernel
def t108224 : CertTree := (.branch false t147505 [(2,t147506),(5,t147507),(6,t147508)])
theorem t108224_ok : checkTreeNode 11 72 10 [2,7,0,3,1,0,0,8,6,5] [] [] t108224 = true := by
  dsimp only [t108224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147505_ok,t147506_ok,t147507_ok,t147508_ok]
  decide +kernel
def t108223 : CertTree := (.branch false t147501 [(2,t147502),(5,t147503),(7,t147504)])
theorem t108223_ok : checkTreeNode 11 72 10 [2,7,0,3,1,0,8,0,6,5] [] [] t108223 = true := by
  dsimp only [t108223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147501_ok,t147502_ok,t147503_ok,t147504_ok]
  decide +kernel
def t108222 : CertTree := (.branch false t147497 [(2,t147498),(5,t147499),(6,t147500)])
theorem t108222_ok : checkTreeNode 11 72 10 [2,7,0,3,1,0,0,8,5,6] [] [] t108222 = true := by
  dsimp only [t108222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147497_ok,t147498_ok,t147499_ok,t147500_ok]
  decide +kernel
def t68725 : CertTree := (.dual 10000 [(333,p 0x99262883106962882),(667,p 0x89062873106962882)] [])
theorem t68725_ok : checkTreeNode 11 72 9 [2,0,0,3,1,0,8,7,6,5] [] [] t68725 = true := by
  decide +kernel
def t68724 : CertTree := (.dual 10000 [(3333,p 0x839c58a1082),(3334,p 0x739c1084)] [])
theorem t68724_ok : checkTreeNode 11 72 9 [2,0,0,3,1,8,0,7,6,5] [] [] t68724 = true := by
  decide +kernel
def t68723 : CertTree := (.conflictDup 2 4 8 10)
theorem t68723_ok : checkTreeNode 11 72 9 [2,0,8,3,1,0,0,7,6,5] [] [] t68723 = true := by
  decide +kernel
def t68722 : CertTree := (.branch false t108225 [(2,t108226),(5,t108227),(6,t108228)])
theorem t68722_ok : checkTreeNode 11 72 9 [2,8,0,3,1,0,0,7,6,5] [] [] t68722 = true := by
  dsimp only [t68722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108225_ok,t108226_ok,t108227_ok,t108228_ok]
  decide +kernel
def t68721 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t68721_ok : checkTreeNode 11 72 9 [2,0,0,3,1,0,0,7,6,5] [8] [] t68721 = true := by
  decide +kernel
def t68720 : CertTree := (.advance 0 2 t108224)
theorem t68720_ok : checkTreeNode 11 72 9 [2,7,0,3,1,0,0,8,6,5] [] [] t68720 = true := by
  dsimp only [t68720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108224_ok]
  decide +kernel
def t68719 : CertTree := (.advance 0 2 t108223)
theorem t68719_ok : checkTreeNode 11 72 9 [2,7,0,3,1,0,8,0,6,5] [] [] t68719 = true := by
  dsimp only [t68719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108223_ok]
  decide +kernel
def t68718 : CertTree := (.conflictDup 0 2 4 6)
theorem t68718_ok : checkTreeNode 11 72 9 [2,7,0,3,1,8,0,0,6,5] [] [] t68718 = true := by
  decide +kernel
def t68717 : CertTree := (.conflictDup 2 4 8 10)
theorem t68717_ok : checkTreeNode 11 72 9 [2,7,8,3,1,0,0,0,6,5] [] [] t68717 = true := by
  decide +kernel
def t68716 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t68716_ok : checkTreeNode 11 72 9 [2,7,0,3,1,0,0,0,6,5] [8] [] t68716 = true := by
  decide +kernel
def t68715 : CertTree := (.advance 0 2 t108222)
theorem t68715_ok : checkTreeNode 11 72 9 [2,7,0,3,1,0,0,8,5,6] [] [] t68715 = true := by
  dsimp only [t68715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108222_ok]
  decide +kernel
def t68714 : CertTree := (.dual 10 [(1,p 0x2a520e448314418834518828c2),(1,p 0x4210)] [])
theorem t68714_ok : checkTreeNode 11 72 9 [2,7,0,3,1,0,8,0,5,6] [] [] t68714 = true := by
  decide +kernel
def t68713 : CertTree := (.conflictDup 0 2 4 6)
theorem t68713_ok : checkTreeNode 11 72 9 [2,7,0,3,1,8,0,0,5,6] [] [] t68713 = true := by
  decide +kernel
def t68712 : CertTree := (.conflictDup 2 4 8 10)
theorem t68712_ok : checkTreeNode 11 72 9 [2,7,8,3,1,0,0,0,5,6] [] [] t68712 = true := by
  decide +kernel
def t68711 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t68711_ok : checkTreeNode 11 72 9 [2,7,0,3,1,0,0,0,5,6] [8] [] t68711 = true := by
  decide +kernel
def t37055 : CertTree := (.branch false t68721 [(1,t68722),(2,t68723),(5,t68724),(6,t68725)])
theorem t37055_ok : checkTreeNode 11 72 8 [2,0,0,3,1,0,0,7,6,5] [] [] t37055 = true := by
  dsimp only [t37055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68721_ok,t68722_ok,t68723_ok,t68724_ok,t68725_ok]
  decide +kernel
def t37054 : CertTree := (.dual 10 [(1,p 0x54a41c89062883106962882),(1,p 0x84201084),(1,p 0x1084)] [])
theorem t37054_ok : checkTreeNode 11 72 8 [2,0,0,3,1,0,7,0,6,5] [] [] t37054 = true := by
  decide +kernel
def t37053 : CertTree := (.conflictDup 3 6 8 10)
theorem t37053_ok : checkTreeNode 11 72 8 [2,0,0,3,1,7,0,0,6,5] [] [] t37053 = true := by
  decide +kernel
def t37052 : CertTree := (.conflictDup 2 5 8 10)
theorem t37052_ok : checkTreeNode 11 72 8 [2,0,7,3,1,0,0,0,6,5] [] [] t37052 = true := by
  decide +kernel
def t37051 : CertTree := (.branch false t68716 [(2,t68717),(5,t68718),(6,t68719),(7,t68720)])
theorem t37051_ok : checkTreeNode 11 72 8 [2,7,0,3,1,0,0,0,6,5] [] [] t37051 = true := by
  dsimp only [t37051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68716_ok,t68717_ok,t68718_ok,t68719_ok,t68720_ok]
  decide +kernel
def t37050 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t37050_ok : checkTreeNode 11 72 8 [2,0,0,3,1,0,0,0,6,5] [7] [] t37050 = true := by
  decide +kernel
def t37049 : CertTree := (.dual 10000 [(333,p 0x2a99262883106962882),(667,p 0x2a89062873106962882)] [])
theorem t37049_ok : checkTreeNode 11 72 8 [2,0,0,3,1,0,0,7,5,6] [] [] t37049 = true := by
  decide +kernel
def t37048 : CertTree := (.dual 10 [(1,p 0x54a41c89062883106962882),(1,p 0x84201084),(1,p 0x1084)] [])
theorem t37048_ok : checkTreeNode 11 72 8 [2,0,0,3,1,0,7,0,5,6] [] [] t37048 = true := by
  decide +kernel
def t37047 : CertTree := (.conflictDup 3 6 8 10)
theorem t37047_ok : checkTreeNode 11 72 8 [2,0,0,3,1,7,0,0,5,6] [] [] t37047 = true := by
  decide +kernel
def t37046 : CertTree := (.conflictDup 2 5 8 10)
theorem t37046_ok : checkTreeNode 11 72 8 [2,0,7,3,1,0,0,0,5,6] [] [] t37046 = true := by
  decide +kernel
def t37045 : CertTree := (.branch false t68711 [(2,t68712),(5,t68713),(6,t68714),(7,t68715)])
theorem t37045_ok : checkTreeNode 11 72 8 [2,7,0,3,1,0,0,0,5,6] [] [] t37045 = true := by
  dsimp only [t37045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68711_ok,t68712_ok,t68713_ok,t68714_ok,t68715_ok]
  decide +kernel
def t37044 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t37044_ok : checkTreeNode 11 72 8 [2,0,0,3,1,0,0,0,5,6] [7] [] t37044 = true := by
  decide +kernel
def t17285 : CertTree := (.branch false t37050 [(1,t37051),(2,t37052),(5,t37053),(6,t37054),(7,t37055)])
theorem t17285_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,0,0,6,5] [] [] t17285 = true := by
  dsimp only [t17285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37050_ok,t37051_ok,t37052_ok,t37053_ok,t37054_ok,t37055_ok]
  decide +kernel
def t17284 : CertTree := (.dual 10 [(1,p 0x1529282a89062883106962882),(2,p 0x94a41084)] [])
theorem t17284_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,0,6,0,5] [] [] t17284 = true := by
  decide +kernel
def t17283 : CertTree := (.dual 9 [(1,p 0x1554a41c89062883105962882),(1,p 0x94a41084)] [])
theorem t17283_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,6,0,0,5] [] [] t17283 = true := by
  decide +kernel
def t17282 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t17282_ok : checkTreeNode 11 72 7 [2,0,0,3,1,6,0,0,0,5] [] [] t17282 = true := by
  decide +kernel
def t17281 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t17281_ok : checkTreeNode 11 72 7 [2,0,6,3,1,0,0,0,0,5] [] [] t17281 = true := by
  decide +kernel
def t17280 : CertTree := (.dual 10 [(1,p 0x15555448314418834518828c2),(1,p 0x264210)] [])
theorem t17280_ok : checkTreeNode 11 72 7 [2,6,0,3,1,0,0,0,0,5] [] [] t17280 = true := by
  decide +kernel
def t17279 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t17279_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,0,0,0,5] [6] [] t17279 = true := by
  decide +kernel
def t17278 : CertTree := (.branch false t37044 [(1,t37045),(2,t37046),(5,t37047),(6,t37048),(7,t37049)])
theorem t17278_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,0,0,5,6] [] [] t17278 = true := by
  dsimp only [t17278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37044_ok,t37045_ok,t37046_ok,t37047_ok,t37048_ok,t37049_ok]
  decide +kernel
def t17277 : CertTree := (.dual 10 [(1,p 0x2a529229482a89062873106962882),(1,p 0xa94a48f18c60a1082)] [])
theorem t17277_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,0,6,5,0] [] [] t17277 = true := by
  decide +kernel
def t17276 : CertTree := (.dual 9998 [(357,p 0x2a529254a41ca9262893106962882),(714,p 0x2a529254a41c88e62873105962882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17276_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,6,0,5,0] [] [] t17276 = true := by
  decide +kernel
def t17275 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t17275_ok : checkTreeNode 11 72 7 [2,0,0,3,1,6,0,0,5,0] [] [] t17275 = true := by
  decide +kernel
def t17274 : CertTree := (.dual 10000 [(385,p 0x2a52925554c731439881cc3162882),(1153,p 0x1529492a9a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t17274_ok : checkTreeNode 11 72 7 [2,0,6,3,1,0,0,0,5,0] [] [] t17274 = true := by
  decide +kernel
def t17273 : CertTree := (.dual 10002 [(370,p 0x2a52925554c8314418834618830c2),(618,p 0x2a529255544731439882c518828c2),(61,p 0x2a52924cf3463143188),(247,p 0x54a52499e318c),(432,p 0x54a52489e318c),(247,p 0x1529492239ce),(62,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t17273_ok : checkTreeNode 11 72 7 [2,6,0,3,1,0,0,0,5,0] [] [] t17273 = true := by
  decide +kernel
def t17272 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t17272_ok : checkTreeNode 11 72 7 [2,0,0,3,1,0,0,0,5,0] [6] [] t17272 = true := by
  decide +kernel
def t6101 : CertTree := (.branch false t17279 [(1,t17280),(2,t17281),(5,t17282),(6,t17283),(7,t17284),(8,t17285)])
theorem t6101_ok : checkTreeNode 11 72 6 [2,0,0,3,1,0,0,0,0,5] [] [] t6101 = true := by
  dsimp only [t6101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17279_ok,t17280_ok,t17281_ok,t17282_ok,t17283_ok,t17284_ok,t17285_ok]
  decide +kernel
def t6100 : CertTree := (.branch false t17272 [(1,t17273),(2,t17274),(5,t17275),(6,t17276),(7,t17277),(9,t17278)])
theorem t6100_ok : checkTreeNode 11 72 6 [2,0,0,3,1,0,0,0,5,0] [] [] t6100 = true := by
  dsimp only [t6100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17272_ok,t17273_ok,t17274_ok,t17275_ok,t17276_ok,t17277_ok,t17278_ok]
  decide +kernel
def t6099 : CertTree := (.dual 9998 [(816,p 0x55529282a99062883106962882),(102,p 0x55529282a88e62873105962882),(102,p 0x55529282268c62863105962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t6099_ok : checkTreeNode 11 72 6 [2,0,0,3,1,0,0,5,0,0] [] [] t6099 = true := by
  decide +kernel
def t6098 : CertTree := (.dual 50 [(2,p 0x55554a41ca92628931069a2882),(1,p 0x55554a41c88e62873106962882),(2,p 0x55554a41c78e62873105962882),(3,p 0x155484201084),(2,p 0x154c84201084),(3,p 0x5494a41084),(17,p 0x5294)] [])
theorem t6098_ok : checkTreeNode 11 72 6 [2,0,0,3,1,0,5,0,0,0] [] [] t6098 = true := by
  decide +kernel
def t6097 : CertTree := (.dual 50 [(2,p 0x55555528e612728939069a2882),(1,p 0x55555520e60e72873906962882),(2,p 0x5555551ce60e72873905962882),(3,p 0x155484201084),(2,p 0x154c84201084),(3,p 0x5494a41084),(17,p 0x5294)] [])
theorem t6097_ok : checkTreeNode 11 72 6 [2,0,0,3,1,5,0,0,0,0] [] [] t6097 = true := by
  decide +kernel
def t6096 : CertTree := (.dual 10000 [(263,p 0x5555554c731439881cc3162882),(921,p 0x555555446314318818c3122082),(132,p 0x5555533c6314318818c3122082),(263,p 0x5554d11cc6122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t6096_ok : checkTreeNode 11 72 6 [2,0,5,3,1,0,0,0,0,0] [] [] t6096 = true := by
  decide +kernel
def t6095 : CertTree := (.dual 10000 [(909,p 0x555555448314398834618828c2),(909,p 0xaa689e318c),(909,p 0x2a9a239ce),(909,p 0xaa64210),(1819,p 0x2a4a52)] [])
theorem t6095_ok : checkTreeNode 11 72 6 [2,5,0,3,1,0,0,0,0,0] [] [] t6095 = true := by
  decide +kernel
def t6094 : CertTree := (.dual 30 [(1,p 0xaaaaaaa9062873106962882),(2,p 0xaaaaaa88e62863105922082),(2,p 0x55554f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t6094_ok : checkTreeNode 11 72 6 [2,0,0,3,1,0,0,0,0,0] [5] [] t6094 = true := by
  decide +kernel
def t1699 : CertTree := (.branch false t6094 [(1,t6095),(2,t6096),(5,t6097),(6,t6098),(7,t6099),(8,t6100),(9,t6101)])
theorem t1699_ok : checkTreeNode 11 72 5 [2,0,0,3,1,0,0,0,0,0] [] [] t1699 = true := by
  dsimp only [t1699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6094_ok,t6095_ok,t6096_ok,t6097_ok,t6098_ok,t6099_ok,t6100_ok,t6101_ok]
  decide +kernel
def t323 : CertTree := (.advance 3 5 t1699)
theorem t323_ok : checkTreeNode 11 72 4 [2,0,0,3,1,0,0,0,0,0] [] [] t323 = true := by
  dsimp only [t323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1699_ok]
  decide +kernel
end Pure11L72
