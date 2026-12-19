import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t38296 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38296_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,7,2,6,4] [] [] t38296 = true := by
  decide +kernel
def t38295 : CertTree := (.conflictDup 4 6 7 9)
theorem t38295_ok : checkTreeNode 11 72 8 [5,0,3,0,1,7,0,2,6,4] [] [] t38295 = true := by
  decide +kernel
def t38294 : CertTree := (.conflictDup 2 4 8 10)
theorem t38294_ok : checkTreeNode 11 72 8 [5,0,3,7,1,0,0,2,6,4] [] [] t38294 = true := by
  decide +kernel
def t38293 : CertTree := (.conflictDup 1 3 8 10)
theorem t38293_ok : checkTreeNode 11 72 8 [5,7,3,0,1,0,0,2,6,4] [] [] t38293 = true := by
  decide +kernel
def t38292 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38292_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,0,2,6,4] [7] [] t38292 = true := by
  decide +kernel
def t38291 : CertTree := (.conflictDup 0 2 8 10)
theorem t38291_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,0,2,7,4] [] [] t38291 = true := by
  decide +kernel
def t38290 : CertTree := (.conflictDup 1 3 6 8)
theorem t38290_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,7,2,0,4] [] [] t38290 = true := by
  decide +kernel
def t38289 : CertTree := (.dual 10000 [(909,p 0x54a4a0a92730939468c41862082902),(455,p 0x54a4a041ce),(454,p 0x264a50)] [])
theorem t38289_ok : checkTreeNode 11 72 8 [5,6,3,0,1,7,0,2,0,4] [] [] t38289 = true := by
  decide +kernel
def t38288 : CertTree := (.conflictDup 0 2 2 5)
theorem t38288_ok : checkTreeNode 11 72 8 [5,6,3,7,1,0,0,2,0,4] [] [] t38288 = true := by
  decide +kernel
def t38287 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38287_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,0,2,0,4] [7] [] t38287 = true := by
  decide +kernel
def t38286 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38286_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,7,2,6,5] [] [] t38286 = true := by
  decide +kernel
def t38285 : CertTree := (.conflictDup 4 6 7 9)
theorem t38285_ok : checkTreeNode 11 72 8 [4,0,3,0,1,7,0,2,6,5] [] [] t38285 = true := by
  decide +kernel
def t38284 : CertTree := (.conflictDup 2 5 8 10)
theorem t38284_ok : checkTreeNode 11 72 8 [4,0,3,7,1,0,0,2,6,5] [] [] t38284 = true := by
  decide +kernel
def t38283 : CertTree := (.conflictDup 0 2 8 10)
theorem t38283_ok : checkTreeNode 11 72 8 [4,7,3,0,1,0,0,2,6,5] [] [] t38283 = true := by
  decide +kernel
def t38282 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38282_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,0,2,6,5] [7] [] t38282 = true := by
  decide +kernel
def t38281 : CertTree := (.conflictDup 1 3 7 9)
theorem t38281_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,0,2,7,5] [] [] t38281 = true := by
  decide +kernel
def t38280 : CertTree := (.conflictDup 1 3 6 8)
theorem t38280_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,7,2,0,5] [] [] t38280 = true := by
  decide +kernel
def t38279 : CertTree := (.dual 10 [(1,p 0x54a4a0a92730939468c41852082902),(1,p 0x264a50)] [])
theorem t38279_ok : checkTreeNode 11 72 8 [4,6,3,0,1,7,0,2,0,5] [] [] t38279 = true := by
  decide +kernel
def t38278 : CertTree := (.conflictDup 0 2 2 4)
theorem t38278_ok : checkTreeNode 11 72 8 [4,6,3,7,1,0,0,2,0,5] [] [] t38278 = true := by
  decide +kernel
def t38277 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38277_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,0,2,0,5] [7] [] t38277 = true := by
  decide +kernel
def t18288 : CertTree := (.branch false t38292 [(1,t38293),(3,t38294),(5,t38295),(6,t38296)])
theorem t18288_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,0,2,6,4] [] [] t18288 = true := by
  dsimp only [t18288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38292_ok,t38293_ok,t38294_ok,t38295_ok,t38296_ok]
  decide +kernel
def t18287 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18287_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,6,2,0,4] [] [] t18287 = true := by
  decide +kernel
def t18286 : CertTree := (.dual 10000 [(455,p 0xa94941528e614728d18831a2882),(454,p 0xa94941524e612728d18831a2882),(1818,p 0x94a41084)] [])
theorem t18286_ok : checkTreeNode 11 72 7 [5,0,3,0,1,6,0,2,0,4] [] [] t18286 = true := by
  decide +kernel
def t18285 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18285_ok : checkTreeNode 11 72 7 [5,0,3,6,1,0,0,2,0,4] [] [] t18285 = true := by
  decide +kernel
def t18284 : CertTree := (.branch false t38287 [(3,t38288),(5,t38289),(6,t38290),(8,t38291)])
theorem t18284_ok : checkTreeNode 11 72 7 [5,6,3,0,1,0,0,2,0,4] [] [] t18284 = true := by
  dsimp only [t18284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38287_ok,t38288_ok,t38289_ok,t38290_ok,t38291_ok]
  decide +kernel
def t18283 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18283_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,0,2,0,4] [6] [] t18283 = true := by
  decide +kernel
def t18282 : CertTree := (.branch false t38282 [(1,t38283),(3,t38284),(5,t38285),(6,t38286)])
theorem t18282_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,2,6,5] [] [] t18282 = true := by
  dsimp only [t18282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38282_ok,t38283_ok,t38284_ok,t38285_ok,t38286_ok]
  decide +kernel
def t18281 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18281_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,6,2,0,5] [] [] t18281 = true := by
  decide +kernel
def t18280 : CertTree := (.dual 10000 [(455,p 0xa94941528e614728d18831a2882),(454,p 0xa94941524e612728d18831a2882),(1818,p 0x94a41084)] [])
theorem t18280_ok : checkTreeNode 11 72 7 [4,0,3,0,1,6,0,2,0,5] [] [] t18280 = true := by
  decide +kernel
def t18279 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18279_ok : checkTreeNode 11 72 7 [4,0,3,6,1,0,0,2,0,5] [] [] t18279 = true := by
  decide +kernel
def t18278 : CertTree := (.branch false t38277 [(3,t38278),(5,t38279),(6,t38280),(8,t38281)])
theorem t18278_ok : checkTreeNode 11 72 7 [4,6,3,0,1,0,0,2,0,5] [] [] t18278 = true := by
  dsimp only [t18278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38277_ok,t38278_ok,t38279_ok,t38280_ok,t38281_ok]
  decide +kernel
def t18277 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18277_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,2,0,5] [6] [] t18277 = true := by
  decide +kernel
def t6622 : CertTree := (.dual 10000 [(392,p 0x55528c51a31062c9),(196,p 0x55320c51a31062c9),(1177,p 0x4cd18c51629061c7),(588,p 0x1a318a1c3)] [])
theorem t6622_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,2,5,4] [] [] t6622 = true := by
  decide +kernel
def t6621 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6621_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,5,2,0,4] [] [] t6621 = true := by
  decide +kernel
def t6620 : CertTree := (.dual 20 [(2,p 0x1529282a51cc20e51a3106349),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t6620_ok : checkTreeNode 11 72 6 [0,0,3,0,1,5,0,2,0,4] [] [] t6620 = true := by
  decide +kernel
def t6619 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t6619_ok : checkTreeNode 11 72 6 [0,0,3,5,1,0,0,2,0,4] [] [] t6619 = true := by
  decide +kernel
def t6618 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t6618_ok : checkTreeNode 11 72 6 [0,5,3,0,1,0,0,2,0,4] [] [] t6618 = true := by
  decide +kernel
def t6617 : CertTree := (.branch false t18283 [(1,t18284),(3,t18285),(5,t18286),(6,t18287),(8,t18288)])
theorem t6617_ok : checkTreeNode 11 72 6 [5,0,3,0,1,0,0,2,0,4] [] [] t6617 = true := by
  dsimp only [t6617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18283_ok,t18284_ok,t18285_ok,t18286_ok,t18287_ok,t18288_ok]
  decide +kernel
def t6616 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t6616_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,2,0,4] [5] [] t6616 = true := by
  decide +kernel
def t6615 : CertTree := (.branch false t18277 [(1,t18278),(3,t18279),(5,t18280),(6,t18281),(8,t18282)])
theorem t6615_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,2,0,5] [] [] t6615 = true := by
  dsimp only [t6615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18277_ok,t18278_ok,t18279_ok,t18280_ok,t18281_ok,t18282_ok]
  decide +kernel
def t6614 : CertTree := (.dual 10000 [(833,p 0x2a529229482a992628d1883162882),(417,p 0xa94a48a52099a318a14840e1882),(417,p 0xa94a48a52079a318a14840e1882),(4166,p 0x5294)] [])
theorem t6614_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,2,5,0] [] [] t6614 = true := by
  decide +kernel
def t6613 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6613_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,5,2,0,0] [] [] t6613 = true := by
  decide +kernel
def t6612 : CertTree := (.dual 9998 [(714,p 0x2aa94941528e614729118831a3082),(1429,p 0x1525290a1082)] [])
theorem t6612_ok : checkTreeNode 11 72 6 [4,0,3,0,1,5,0,2,0,0] [] [] t6612 = true := by
  decide +kernel
def t6611 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t6611_ok : checkTreeNode 11 72 6 [4,0,3,5,1,0,0,2,0,0] [] [] t6611 = true := by
  decide +kernel
def t6610 : CertTree := (.dual 10000 [(833,p 0x2aa94941544831468c41852082902),(834,p 0x2aa9494113463142908),(833,p 0x154c94a089a318a)] [])
theorem t6610_ok : checkTreeNode 11 72 6 [4,5,3,0,1,0,0,2,0,0] [] [] t6610 = true := by
  decide +kernel
def t6609 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t6609_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,2,0,0] [5] [] t6609 = true := by
  decide +kernel
def t1876 : CertTree := (.branch false t6616 [(0,t6617),(1,t6618),(3,t6619),(5,t6620),(6,t6621),(8,t6622)])
theorem t1876_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,2,0,4] [] [] t1876 = true := by
  dsimp only [t1876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6616_ok,t6617_ok,t6618_ok,t6619_ok,t6620_ok,t6621_ok,t6622_ok]
  decide +kernel
def t1875 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1875_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,2,4,0] [] [] t1875 = true := by
  decide +kernel
def t1874 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e31062cb),(2,p 0x55529281493911cc51a2906249),(2,p 0xaaa52503c631429081c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t1874_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,4,2,0,0] [] [] t1874 = true := by
  decide +kernel
def t1873 : CertTree := (.dual 10000 [(714,p 0x55529282a51cc28e51e390634d),(715,p 0xaaa4a501c7),(3571,p 0x14a503)] [])
theorem t1873_ok : checkTreeNode 11 72 5 [0,0,3,0,1,4,0,2,0,0] [] [] t1873 = true := by
  decide +kernel
def t1872 : CertTree := (.dual 30 [(1,p 0x55529282aa90628731031862cb),(2,p 0x2aa9494154473143188249),(2,p 0x1554a4a079e318a1c7),(1,p 0x1529291e318c145),(9,p 0x14a503)] [])
theorem t1872_ok : checkTreeNode 11 72 5 [0,0,3,4,1,0,0,2,0,0] [] [] t1872 = true := by
  decide +kernel
def t1871 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d18830c410b),(333,p 0x55529282a890628b14830a4107),(111,p 0x55529282268c628b14830a4107),(889,p 0x55529282268c6287),(2667,p 0x14a503)] [])
theorem t1871_ok : checkTreeNode 11 72 5 [0,4,3,0,1,0,0,2,0,0] [] [] t1871 = true := by
  decide +kernel
def t1870 : CertTree := (.branch false t6609 [(1,t6610),(3,t6611),(5,t6612),(6,t6613),(8,t6614),(9,t6615)])
theorem t1870_ok : checkTreeNode 11 72 5 [4,0,3,0,1,0,0,2,0,0] [] [] t1870 = true := by
  dsimp only [t1870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6609_ok,t6610_ok,t6611_ok,t6612_ok,t6613_ok,t6614_ok,t6615_ok]
  decide +kernel
def t1869 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e31062cb),(2,p 0xaaa52505511cc51a2906249),(2,p 0x2aa94940f3c631429081c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t1869_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,2,0,0] [4] [] t1869 = true := by
  decide +kernel
def t365 : CertTree := (.dual 30 [(1,p 0x1529492aaaa418a3cd2cb),(2,p 0x1529492aaa2398a34b249),(2,p 0x1529492a79e318a2c71c7),(1,p 0x2a52923c63182108145),(9,p 0x14a503)] [])
theorem t365_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,0,0,2,0] [3] [] t365 = true := by
  decide +kernel
def t363 : CertTree := (.dual 16 [(1,p 0xa94a48a520aa6498a34d2cb),(2,p 0xa94a48a52099a318a2c71c5),(1,p 0x2a529229481a318a2c7145),(1,p 0x294a063183),(2,p 0x14a503)] [])
theorem t363_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,0,2,3,0] [] [] t363 = true := by
  decide +kernel
def t362 : CertTree := (.dual 10002 [(333,p 0xaaa5250292722418a34b249),(1000,p 0xaaa5250292722398a34b249),(334,p 0xaaa5250292722398a2c71c5),(3333,p 0x14a503)] [])
theorem t362_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,3,2,0,0] [] [] t362 = true := by
  decide +kernel
def t361 : CertTree := (.dual 10005 [(556,p 0xaaa525054a39851ca3cd34d),(555,p 0xaaa52503c739839ca3471c7),(556,p 0x55529281e39cc2c71c7),(3333,p 0x14a503)] [])
theorem t361_ok : checkTreeNode 11 72 4 [0,0,0,0,1,3,0,2,0,0] [] [] t361 = true := by
  decide +kernel
def t360 : CertTree := (.dual 50 [(2,p 0xaaa525055524c512620d34b),(1,p 0xaaa52505511cc50e620d2cb),(2,p 0xaaa525054f1cc50e620b2cb),(3,p 0x2a5252143),(5,p 0x2a4a52143),(17,p 0x14a503)] [])
theorem t360_ok : checkTreeNode 11 72 4 [0,0,0,3,1,0,0,2,0,0] [] [] t360 = true := by
  decide +kernel
def t359 : CertTree := (.branch false t1869 [(0,t1870),(1,t1871),(3,t1872),(5,t1873),(6,t1874),(8,t1875),(9,t1876)])
theorem t359_ok : checkTreeNode 11 72 4 [0,0,3,0,1,0,0,2,0,0] [] [] t359 = true := by
  dsimp only [t359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1869_ok,t1870_ok,t1871_ok,t1872_ok,t1873_ok,t1874_ok,t1875_ok,t1876_ok]
  decide +kernel
end Pure11L72
